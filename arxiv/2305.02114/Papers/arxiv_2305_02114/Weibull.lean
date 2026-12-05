module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cheng Li, Ze-Chun Hu, Qian-Qian Zhou,
"A study on the Weibull and Pareto distributions motivated by Chvátal's theorem",
arXiv:2305.02114 (2023-05-03 preprint), https://arxiv.org/abs/2305.02114.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log
public import TauCeti.Probability.Distributions.Weibull.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Minimum Probability Below a Multiple of the Expectation for the Weibull Distribution

Formalization of Section 2 of Cheng Li, Ze-Chun Hu, and Qian-Qian Zhou,
*"A study on the Weibull and Pareto distributions motivated by Chvátal's theorem"*
(`main.tex`, `arXiv:2305.02114`).

For a Weibull random variable $X$ with shape $\alpha > 0$ and scale parameter $\theta^{1/\alpha}$
($\theta > 0$), having density $f(x) = \frac{\alpha}{\theta} x^{\alpha - 1} e^{-x^\alpha / \theta}$
for $x > 0$, and for any $\kappa > 0$, the probability $P(X \le \kappa \mathbb{E}[X])$ is
independent of $\theta$ and equals
$$g_\kappa(\alpha) = 1 - \exp\!\left(-\left(\kappa \Gamma\!\left(\frac{1}{\alpha} + 1\right)
\right)^\alpha\right).$$
Via the substitution $x = \frac{1}{\alpha} + 1 > 1$ and $h_\kappa(x) = \frac{\ln(\kappa \Gamma(x))}
{x - 1}$, we establish:
- For $0 < \kappa \le 1$, $g_\kappa$ is strictly decreasing on $(0, \infty)$ with infimum $0$
  ($0 < \kappa < 1$) or $1 - e^{-e^{-\gamma}}$ ($\kappa = 1$), where
  $\gamma = \sum_{n=1}^\infty \left[\frac{1}{n} - \ln\!\left(1 + \frac{1}{n}\right)\right]$.
- For $\kappa > 1$, $g_\kappa$ attains a unique global minimum at
  $\alpha_0(\kappa) = \frac{1}{x_0(\kappa) - 1}$, where $x_0(\kappa)$ is the unique zero of
  $\varphi_\kappa(x) = (x - 1)\psi(x) - \ln(\kappa \Gamma(x))$ on $(1, \infty)$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2305_02114`:

- **Euler–Mascheroni, polygamma bridges, and digamma series**:
  `hasSum_inv_sub_log_one_add_inv`, `eulerMascheroniConstant_eq_tsum_inv_sub_log`,
  `polygamma_eq_iteratedDeriv_succ_log_Gamma`, `polygamma_zero_eq_deriv_Gamma_div`,
  `hasSum_polygamma_one_of_pos`, `hasSum_digamma_add_eulerMascheroni_of_pos`,
  `real_digamma_eq_sub_eulerMascheroni_add_sub_one_mul_tsum`,
  `real_digamma_eq_sub_eulerMascheroni_sub_inv_add_tsum`,
  `complex_polygamma_eq_iteratedDeriv_succ_logGamma`, `complex_hasSum_polygamma_one`,
  `complex_digamma_eq_sub_eulerMascheroni_add_sub_one_mul_tsum`,
  `complex_digamma_eq_sub_eulerMascheroni_sub_inv_add_tsum`.
- **Weibull density, expectation, and tail probability**:
  `weibullPDFReal_rpow_inv_eq`, `weibullPDFReal_rpow_inv_of_nonpos`,
  `integral_id_weibullMeasure_rpow_inv`, `integral_eq_of_hasLaw_weibullMeasure`,
  `weibullMeanProb`, `weibullMeanProb_def`, `cdf_weibullMeasure_mul_integral`,
  `measureReal_le_mul_integral_weibullMeasure`, `weibullMeanProb_eq_integral`.
- **Auxiliary functions, Section 2 extrema, and witnesses**:
  `weibullH`, `weibullPhi`, `weibullRoot`, `weibullMinShape`,
  `strictMonoOn_weibullH_Ioi_of_le_one`, `tendsto_weibullH_nhdsGT_one_of_lt_one`,
  `not_bddBelow_weibullH_image_of_lt_one`, `sInf_ereal_weibullH_image_of_lt_one`,
  `tendsto_weibullH_one_nhdsGT_one`, `isGLB_weibullH_one_image`, `existsUnique_weibullPhi_eq_zero`,
  `isLeast_weibullH_image`, `strictAntiOn_weibullMeanProb_Ioi_of_le_one`,
  `tendsto_weibullMeanProb_atTop_of_lt_one`, `isGLB_weibullMeanProb_of_lt_one`,
  `tendsto_weibullMeanProb_one_atTop`, `isGLB_weibullMeanProb_one`,
  `isLeast_weibullMeanProb_of_one_lt`, `weibullMeanProb_strictMin_of_one_lt`,
  `isGLB_measureReal_le_mul_integral_weibull_of_lt_one`,
  `isGLB_measureReal_le_mul_integral_weibull_one`,
  `isLeast_measureReal_le_mul_integral_weibull_of_one_lt`,
  `weibull_witness_one_two`, `weibull_witness_one_lt`.

## Source correspondence

- `main.tex` (Section 2, lines 74–227):
  - Eq. `\label{3.1}`: `weibullMeanProb`, `measureReal_le_mul_integral_weibullMeasure`,
    `weibullMeanProb_eq_integral`.
  - Eq. `\label{3.2}`–`\label{3.3}`: `weibullH`, `weibullMeanProb_eq_one_sub_exp_neg_exp_weibullH`.
  - Definition `\label{defi-3.2}`: `complex_polygamma_eq_iteratedDeriv_succ_logGamma`,
    `polygamma_eq_iteratedDeriv_succ_log_Gamma`, `polygamma_zero_eq_deriv_Gamma_div`.
  - Eqs. `\label{3.2-a}`–`\label{3.2-b}`:
    `complex_digamma_eq_sub_eulerMascheroni_sub_inv_add_tsum`,
    `complex_digamma_eq_sub_eulerMascheroni_add_sub_one_mul_tsum`,
    `complex_hasSum_polygamma_one`, `hasSum_polygamma_one_of_pos`,
    `real_digamma_eq_sub_eulerMascheroni_sub_inv_add_tsum`,
    `real_digamma_eq_sub_eulerMascheroni_add_sub_one_mul_tsum`.
  - Lemma `\label{lem-2.2}`: `tendsto_weibullH_nhdsGT_one_of_lt_one`,
    `not_bddBelow_weibullH_image_of_lt_one`, `sInf_ereal_weibullH_image_of_lt_one`,
    `tendsto_weibullH_one_nhdsGT_one`, `isGLB_weibullH_one_image`, `isLeast_weibullH_image`.
  - Proposition `\label{pro-2.1}`: `hasSum_inv_sub_log_one_add_inv`,
    `tendsto_weibullMeanProb_atTop_of_lt_one`, `isGLB_weibullMeanProb_of_lt_one`,
    `tendsto_weibullMeanProb_one_atTop`, `isGLB_weibullMeanProb_one`,
    `existsUnique_weibullPhi_eq_zero`, `isLeast_weibullMeanProb_of_one_lt`,
    `weibullMeanProb_strictMin_of_one_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_02114

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped Topology

/-! ### Euler–Mascheroni series, polygamma bridges, and digamma series -/

/-- Series representation of Euler's constant:
`γ = ∑_{n=1}^∞ (1 / n - log (1 + 1 / n))` (indexed from `n = 0` via `n + 1`). -/
theorem hasSum_inv_sub_log_one_add_inv :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - Real.log (1 + 1 / ((n : ℝ) + 1)))
      Real.eulerMascheroniConstant := by
  have hnonneg (n : ℕ) : 0 ≤ 1 / ((n : ℝ) + 1) - Real.log (1 + 1 / ((n : ℝ) + 1)) := by
    have hpos : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  refine Real.tendsto_eulerMascheroniSeq.congr' ?_
  filter_upwards with N
  have hlog_sum (n : ℕ) :
      Real.log (1 + 1 / ((n : ℝ) + 1)) =
        Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) := by
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [show (1 : ℝ) + 1 / ((n : ℝ) + 1) = ((n : ℝ) + 2) / ((n : ℝ) + 1) by
      field_simp [h1.ne']; ring, Real.log_div h2.ne' h1.ne']
  simp_rw [Finset.sum_sub_distrib, hlog_sum]
  have hharm : ∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_div, add_comm (1 : ℝ) k]
  have htele : ∑ n ∈ Finset.range N, (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) =
      Real.log ((N : ℝ) + 1) := by
    have h := Finset.sum_range_sub (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) N
    simp only [Nat.cast_zero, zero_add, Real.log_one, sub_zero] at h
    convert h using 2 with n
    push_cast; ring_nf
  rw [hharm, htele, Real.eulerMascheroniSeq]

/-- Series identity for Euler's constant:
`γ = ∑' n : ℕ, (1 / (n + 1) - log (1 + 1 / (n + 1)))`. -/
theorem eulerMascheroniConstant_eq_tsum_inv_sub_log :
    Real.eulerMascheroniConstant =
      ∑' n : ℕ, (1 / ((n : ℝ) + 1) - Real.log (1 + 1 / ((n : ℝ) + 1))) :=
  hasSum_inv_sub_log_one_add_inv.tsum_eq.symm

/-- On the positive real axis, `Real.polygamma m x` equals the `(m + 1)`-st derivative of
`Real.log ∘ Real.Gamma` at `x`. -/
theorem polygamma_eq_iteratedDeriv_succ_log_Gamma (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.polygamma m x = iteratedDeriv (m + 1) (Real.log ∘ Real.Gamma) x := by
  have hev : Real.digamma =ᶠ[𝓝 x] deriv (Real.log ∘ Real.Gamma) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y (hy : 0 < y)
    exact Real.digamma_eq_deriv_log_Gamma fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [Real.polygamma_def, hev.iteratedDeriv_eq, iteratedDeriv_succ']

/-- On `(0, ∞)`, `Real.polygamma 0 x = Real.digamma x = deriv (Real.log ∘ Real.Gamma) x =
deriv Real.Gamma x / Real.Gamma x`. -/
theorem polygamma_zero_eq_deriv_Gamma_div {x : ℝ} (hx : 0 < x) :
    Real.polygamma 0 x = Real.digamma x ∧ Real.digamma x = deriv (Real.log ∘ Real.Gamma) x ∧
      deriv (Real.log ∘ Real.Gamma) x = deriv Real.Gamma x / Real.Gamma x := by
  have hlog : Real.digamma x = deriv (Real.log ∘ Real.Gamma) x :=
    Real.digamma_eq_deriv_log_Gamma fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨Real.polygamma_zero x, hlog, ?_⟩
  rw [← hlog, Real.digamma_def, logDeriv_apply]

/-- Real trigamma series representation for `x > 0`:
`ψ^{(1)}(x) = ψ'(x) = ∑' n : ℕ, 1 / (x + n) ^ 2`. -/
theorem hasSum_polygamma_one_of_pos {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ 1 / (x + n) ^ 2) (Real.polygamma 1 x) := by
  simpa [one_div] using Real.hasSum_polygamma_of_pos (m := 1) le_rfl hx

/-- Real digamma series expansion (shift-difference form) for `x > 0`:
`ψ(x) = -γ + (x - 1) * ∑' n : ℕ, 1 / ((n + 1) * (x + n))`. -/
theorem hasSum_digamma_add_eulerMascheroni_of_pos {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ (x - 1) / (((n : ℝ) + 1) * (x + n)))
      (Real.digamma x + Real.eulerMascheroniConstant) := by
  have hnonpole (m : ℕ) : (x : ℂ) ≠ -(m : ℂ) := by
    intro h
    have hx' : x = -(m : ℝ) := by exact_mod_cast h
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hcs := Complex.digamma_eq_gaussSeries hnonpole
  have hre_term (n : ℕ) :
      (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n)).re = 1 / ((n : ℝ) + 1) - 1 / (x + n) := by
    have hc : 1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n) =
        ((1 / ((n : ℝ) + 1) - 1 / (x + n) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.ofReal_re]
  have hre_tsum : (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n))).re =
      Real.digamma x + Real.eulerMascheroniConstant := by
    have heq := congrArg Complex.re hcs
    rw [Complex.digamma_ofReal] at heq
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at heq
    linarith
  have hsum : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / (x + n))
      (Real.digamma x + Real.eulerMascheroniConstant) := by
    simpa only [hre_term, hre_tsum] using
      Complex.hasSum_re (Complex.summable_gaussSeries (x : ℂ)).hasSum
  refine hsum.congr_fun fun n ↦ ?_
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hxn : x + n ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  field_simp [hn1, hxn]
  ring

/-- Real digamma series expansion for `x > 0`:
`ψ(x) = -γ + (x - 1) * ∑' n : ℕ, 1 / ((n + 1) * (x + n))`. -/
theorem real_digamma_eq_sub_eulerMascheroni_add_sub_one_mul_tsum {x : ℝ} (hx : 0 < x) :
    Real.digamma x = -Real.eulerMascheroniConstant +
      (x - 1) * ∑' n : ℕ, 1 / (((n : ℝ) + 1) * (x + n)) := by
  have h := (hasSum_digamma_add_eulerMascheroni_of_pos hx).tsum_eq
  have h' : ∑' n : ℕ, (x - 1) / (((n : ℝ) + 1) * (x + n)) =
      (x - 1) * ∑' n : ℕ, 1 / (((n : ℝ) + 1) * (x + n)) := by
    simp_rw [div_eq_mul_inv, tsum_mul_left, one_mul]
  linarith

/-- Real digamma series expansion for `x > 0` (`n ≥ 1` form, 0-indexed at `n + 1`):
`ψ(x) = -γ - 1 / x + ∑' n : ℕ, x / ((n + 1) * (x + n + 1))`. -/
theorem real_digamma_eq_sub_eulerMascheroni_sub_inv_add_tsum {x : ℝ} (hx : 0 < x) :
    Real.digamma x = -Real.eulerMascheroniConstant - 1 / x +
      ∑' n : ℕ, x / (((n : ℝ) + 1) * (x + ((n : ℝ) + 1))) := by
  have h := hasSum_digamma_add_eulerMascheroni_of_pos hx
  have hshift := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_mul] at hshift
  have htele : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 := by
    have hnonneg : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := fun n ↦ by
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 (by linarith))
    rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
    have hsum (N : ℕ) :
        ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
          1 - 1 / ((N : ℝ) + 1) := by
      have ht := Finset.sum_range_sub' (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) N
      simp only [Nat.cast_zero, zero_add, div_one] at ht
      convert ht using 2 with n
      push_cast; ring_nf
    simp_rw [hsum]
    simpa using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcomb := hshift.add htele
  have hterm (n : ℕ) :
      (x - 1) / (((((n + 1 : ℕ) : ℝ) + 1) * (x + ((n + 1 : ℕ) : ℝ)))) +
        (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
        x / (((n : ℝ) + 1) * (x + ((n : ℝ) + 1))) := by
    push_cast
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hxn : x + ((n : ℝ) + 1) ≠ 0 := by linarith
    field_simp [hn1, hn2, hxn]
    ring
  simp_rw [hterm] at hcomb
  have heq := hcomb.tsum_eq
  have h0 : (x - 1) / (x + 0) = 1 - 1 / x := by
    rw [add_zero]
    field_simp [hx.ne']
  linarith

/-- On the right half-plane `0 < z.re`, `Complex.polygamma m z` equals the `(m + 1)`-st derivative
of `TauCeti.logGamma` at `z`. -/
theorem complex_polygamma_eq_iteratedDeriv_succ_logGamma (m : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Complex.polygamma m z = iteratedDeriv (m + 1) TauCeti.logGamma z := by
  have hev : Complex.digamma =ᶠ[𝓝 z] deriv TauCeti.logGamma := by
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hz] with w (hw : 0 < w.re)
    exact (TauCeti.deriv_logGamma (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).symm
  rw [Complex.polygamma_def, hev.iteratedDeriv_eq, iteratedDeriv_succ']

/-- Complex trigamma series representation away from `-ℕ`:
`ψ^{(1)}(z) = ψ'(z) = ∑' n : ℕ, 1 / (z + n) ^ 2`. -/
theorem complex_hasSum_polygamma_one {z : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0) :
    HasSum (fun n : ℕ ↦ 1 / (z + n) ^ 2) (Complex.polygamma 1 z) := by
  simpa [one_div] using Complex.hasSum_polygamma (m := 1) le_rfl hz

/-- Complex digamma series expansion (shift-difference form) away from `-ℕ`:
`ψ(z) = -γ + (z - 1) * ∑' n : ℕ, 1 / ((n + 1) * (z + n))`. -/
theorem complex_digamma_eq_sub_eulerMascheroni_add_sub_one_mul_tsum {z : ℂ}
    (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    Complex.digamma z = -(Real.eulerMascheroniConstant : ℂ) +
      (z - 1) * ∑' n : ℕ, 1 / (((n : ℂ) + 1) * (z + n)) := by
  have hsum := (Complex.summable_gaussSeries z).hasSum
  have hdig := Complex.digamma_eq_gaussSeries hz
  have hterm (n : ℕ) :
      1 / ((n : ℂ) + 1) - 1 / (z + n) = (z - 1) * (1 / (((n : ℂ) + 1) * (z + n))) := by
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hzn : z + n ≠ 0 := fun h ↦ hz n (eq_neg_of_add_eq_zero_left h)
    field_simp [hn1, hzn]
    ring
  simp_rw [hterm] at hsum
  have hs : Summable fun n : ℕ ↦ 1 / (((n : ℂ) + 1) * (z + n)) := by
    by_cases hz1 : z = 1
    · subst hz1
      have hreal : Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2 :=
        ((summable_nat_add_iff 1).mpr
          (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).congr fun n ↦ by
            push_cast; rfl
      have hcomplex : Summable fun n : ℕ ↦ (((1 : ℝ) / ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast hreal
      refine hcomplex.congr fun n ↦ ?_
      push_cast
      ring
    · have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      have h' := (Complex.summable_gaussSeries z).mul_left (z - 1)⁻¹
      refine h'.congr fun n ↦ ?_
      rw [hterm n, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [hdig]
  congr 1
  rw [← hs.tsum_mul_left]
  refine tsum_congr hterm

/-- Complex digamma series expansion away from `-ℕ`:
`ψ(z) = -γ - 1 / z + ∑' n : ℕ, z / ((n + 1) * (z + n + 1))`. -/
theorem complex_digamma_eq_sub_eulerMascheroni_sub_inv_add_tsum {z : ℂ}
    (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    Complex.digamma z = -(Real.eulerMascheroniConstant : ℂ) - 1 / z +
      ∑' n : ℕ, z / (((n : ℂ) + 1) * (z + ((n : ℂ) + 1))) := by
  have hz0 : z ≠ 0 := by simpa using hz 0
  have hsum := (Complex.summable_gaussSeries z).hasSum
  have hdig := Complex.digamma_eq_gaussSeries hz
  have hsum' : HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) - 1 / (z + n))
      (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ)) := by
    convert hsum using 1
    rw [hdig]
    ring
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum'
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, div_one] at hshift
  have htele : HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + 2)) 1 := by
    have hre : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 := by
      have hnonneg : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := fun n ↦
        sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
      rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
      have hs (N : ℕ) : ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
          1 - 1 / ((N : ℝ) + 1) := by
        have ht := Finset.sum_range_sub' (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) N
        simp only [Nat.cast_zero, zero_add, div_one] at ht
        convert ht using 2 with n; push_cast; ring_nf
      simp_rw [hs]
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hc := hre.map (Complex.ofRealHom : ℝ →+ ℂ) Complex.continuous_ofReal
    refine hc.congr_fun fun n ↦ ?_
    simp [Complex.ofRealHom]
  have hcomb := hshift.add htele
  have hterm (n : ℕ) :
      (1 / (((n + 1 : ℕ) : ℂ) + 1) - 1 / (z + ((n + 1 : ℕ) : ℂ))) +
        (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + 2)) =
        z / (((n : ℂ) + 1) * (z + ((n : ℂ) + 1))) := by
    push_cast
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hn2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (n + 1).succ_ne_zero
    have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
      intro h; exact hz (n + 1) (by push_cast; linear_combination h)
    calc
      (1 / ((n : ℂ) + 1 + 1) - 1 / (z + ((n : ℂ) + 1))) +
          (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + 2))
        = (1 / ((n : ℂ) + 2) - 1 / (z + ((n : ℂ) + 1))) +
            (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + 2)) := by
          rw [show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring]
      _ = 1 / ((n : ℂ) + 1) - 1 / (z + ((n : ℂ) + 1)) := by ring
      _ = z / (((n : ℂ) + 1) * (z + ((n : ℂ) + 1))) := by
          field_simp [hn1, hzn]
          ring
  simp_rw [hterm] at hcomb
  have heq := hcomb.tsum_eq
  rw [add_zero] at heq
  have hrew : 1 - 1 / z = (z - 1) / z := by
    field_simp [hz0]
  linear_combination -heq

/-! ### Weibull density, expectation, and probability `P(X ≤ κ E[X])` -/

/-- Density identity matching the paper's Weibull parameterization
`f(x) = (α / θ) x^{α-1} e^{-x^α/θ}` for `x > 0` (`lam = θ ^ (1 / α)`). -/
theorem weibullPDFReal_rpow_inv_eq {α θ x : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hx : 0 < x) :
    weibullPDFReal α (θ ^ (1 / α)) x = (α / θ) * x ^ (α - 1) * Real.exp (-x ^ α / θ) := by
  have hlam : 0 < θ ^ (1 / α) := Real.rpow_pos_of_pos hθ (1 / α)
  rw [weibullPDFReal_of_pos hα hlam hx]
  have hpow1 : (x / θ ^ (1 / α)) ^ (α - 1) = x ^ (α - 1) / (θ ^ (1 / α)) ^ (α - 1) :=
    Real.div_rpow hx.le hlam.le _
  have hpow2 : (x / θ ^ (1 / α)) ^ α = x ^ α / θ := by
    rw [Real.div_rpow hx.le hlam.le, ← Real.rpow_mul hθ.le, one_div_mul_cancel hα.ne',
      Real.rpow_one]
  have hprod : θ ^ (1 / α) * (θ ^ (1 / α)) ^ (α - 1) = θ := by
    calc
      θ ^ (1 / α) * (θ ^ (1 / α)) ^ (α - 1)
        = (θ ^ (1 / α)) ^ (1 : ℝ) * (θ ^ (1 / α)) ^ (α - 1) := by rw [Real.rpow_one]
      _ = (θ ^ (1 / α)) ^ (1 + (α - 1)) := by rw [← Real.rpow_add hlam]
      _ = (θ ^ (1 / α)) ^ α := by rw [show (1 : ℝ) + (α - 1) = α by ring]
      _ = θ := by rw [← Real.rpow_mul hθ.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  rw [hpow1, hpow2]
  have hne1 : (θ ^ (1 / α)) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  calc
    α / θ ^ (1 / α) * (x ^ (α - 1) / (θ ^ (1 / α)) ^ (α - 1)) * Real.exp (-(x ^ α / θ))
      = α / (θ ^ (1 / α) * (θ ^ (1 / α)) ^ (α - 1)) * x ^ (α - 1) *
          Real.exp (-x ^ α / θ) := by
        rw [neg_div]; field_simp [hlam.ne', hne1]
    _ = α / θ * x ^ (α - 1) * Real.exp (-x ^ α / θ) := by rw [hprod]

/-- Outside `(0, ∞)`, the Weibull density vanishes. -/
theorem weibullPDFReal_rpow_inv_of_nonpos {α θ x : ℝ} (hx : x ≤ 0) :
    weibullPDFReal α (θ ^ (1 / α)) x = 0 :=
  weibullPDFReal_of_nonpos hx α (θ ^ (1 / α))

/-- Mean of the Weibull distribution in the paper's parameterization:
`E[X] = θ ^ (1 / α) * Γ(1 / α + 1)`. -/
theorem integral_id_weibullMeasure_rpow_inv {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    ∫ y, y ∂weibullMeasure α (θ ^ (1 / α)) = θ ^ (1 / α) * Real.Gamma (1 / α + 1) := by
  rw [integral_id_weibullMeasure hα (Real.rpow_pos_of_pos hθ (1 / α)), add_comm (1 / α) 1]

/-- Expectation of any random variable with law `weibullMeasure α (θ ^ (1 / α))`. -/
theorem integral_eq_of_hasLaw_weibullMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    (hX : HasLaw X (weibullMeasure α (θ ^ (1 / α))) P) :
    ∫ ω, X ω ∂P = θ ^ (1 / α) * Real.Gamma (1 / α + 1) := by
  rw [← integral_id_weibullMeasure_rpow_inv hα hθ]
  exact hX.integral_eq

/-- The probability function `g_κ(α) := 1 - exp(-(κ * Γ(1 / α + 1)) ^ α)`. -/
def weibullMeanProb (κ α : ℝ) : ℝ :=
  1 - Real.exp (- (κ * Real.Gamma (1 / α + 1)) ^ α)

/-- Definitional expansion of `weibullMeanProb`. -/
theorem weibullMeanProb_def (κ α : ℝ) :
    weibullMeanProb κ α = 1 - Real.exp (- (κ * Real.Gamma (1 / α + 1)) ^ α) := rfl

/-- Explicit CDF evaluation at `κ * E[X]`: independent of `θ`, it equals `weibullMeanProb κ α`. -/
theorem cdf_weibullMeasure_mul_integral {α θ κ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hκ : 0 < κ) :
    cdf (weibullMeasure α (θ ^ (1 / α)))
      (κ * ∫ y, y ∂weibullMeasure α (θ ^ (1 / α))) = weibullMeanProb κ α := by
  have hlam : 0 < θ ^ (1 / α) := Real.rpow_pos_of_pos hθ (1 / α)
  have hΓ : 0 < Real.Gamma (1 / α + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [integral_id_weibullMeasure_rpow_inv hα hθ, cdf_weibullMeasure_eq hα hlam]
  have hpos : 0 < κ * (θ ^ (1 / α) * Real.Gamma (1 / α + 1)) := by positivity
  rw [ite_eq_right (not_le.mpr hpos)]
  have hdiv : κ * (θ ^ (1 / α) * Real.Gamma (1 / α + 1)) / θ ^ (1 / α) =
      κ * Real.Gamma (1 / α + 1) := by
    field_simp [hlam.ne']
  rw [hdiv, weibullMeanProb_def]

/-- Probability `P(X ≤ κ E[X]) = weibullMeanProb κ α` for any random variable `X` with law
`weibullMeasure α (θ ^ (1 / α))` (showing independence of `θ`). -/
theorem measureReal_le_mul_integral_weibullMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α θ κ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hκ : 0 < κ)
    (hX : HasLaw X (weibullMeasure α (θ ^ (1 / α))) P) :
    P.real {ω | X ω ≤ κ * ∫ ω', X ω' ∂P} = weibullMeanProb κ α := by
  let _ : IsProbabilityMeasure (weibullMeasure α (θ ^ (1 / α))) :=
    isProbabilityMeasure_weibullMeasure hα (Real.rpow_pos_of_pos hθ (1 / α))
  rw [integral_eq_of_hasLaw_weibullMeasure hα hθ hX]
  have hpre : {ω | X ω ≤ κ * (θ ^ (1 / α) * Real.Gamma (1 / α + 1))} =
      X ⁻¹' Set.Iic (κ * (θ ^ (1 / α) * Real.Gamma (1 / α + 1))) := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Iic,
    hX.map_eq, ← measureReal_def, ← cdf_eq_real,
    ← integral_id_weibullMeasure_rpow_inv hα hθ]
  exact cdf_weibullMeasure_mul_integral hα hθ hκ

/-- Direct change-of-variables integral identity for the Weibull tail probability:
`∫ t in (0, κ * θ^(1/α) * Γ(1/α + 1)], (α / θ) * t^(α - 1) * exp(-t^α / θ) =`
`weibullMeanProb κ α`. -/
theorem weibullMeanProb_eq_integral {α θ κ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hκ : 0 < κ) :
    ∫ t in Set.Ioc 0 (κ * θ ^ (1 / α) * Real.Gamma (1 / α + 1)),
      (α / θ) * t ^ (α - 1) * Real.exp (-t ^ α / θ) = weibullMeanProb κ α := by
  have hlam : 0 < θ ^ (1 / α) := Real.rpow_pos_of_pos hθ (1 / α)
  set c := κ * θ ^ (1 / α) * Real.Gamma (1 / α + 1)
  let _ : IsProbabilityMeasure (weibullMeasure α (θ ^ (1 / α))) :=
    isProbabilityMeasure_weibullMeasure hα hlam
  have hcdf : cdf (weibullMeasure α (θ ^ (1 / α))) c = weibullMeanProb κ α := by
    have h0 := cdf_weibullMeasure_mul_integral hα hθ hκ
    rw [integral_id_weibullMeasure_rpow_inv hα hθ] at h0
    simpa only [c, mul_assoc] using h0
  have heq_Ioc : ∫ t in Set.Ioc 0 c, (α / θ) * t ^ (α - 1) * Real.exp (-t ^ α / θ) =
      ∫ t in Set.Ioc 0 c, weibullPDFReal α (θ ^ (1 / α)) t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    exact (weibullPDFReal_rpow_inv_eq hα hθ ht.1).symm
  have hIic : ∫ t in Set.Iic c, weibullPDFReal α (θ ^ (1 / α)) t =
      ∫ t in Set.Ioc 0 c, weibullPDFReal α (θ ^ (1 / α)) t := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Iic.nullMeasurableSet
      (fun _ h ↦ h.2) ?_
    filter_upwards with t ht
    exact weibullPDFReal_rpow_inv_of_nonpos (not_lt.mp fun ht0 ↦ ht.2 ⟨ht0, ht.1⟩)
  have hint : IntegrableOn (weibullPDFReal α (θ ^ (1 / α))) (Set.Iic c) :=
    (integrable_weibullPDFReal α _).integrableOn
  have hlint : ∫⁻ a in Set.Iic c, weibullPDF α (θ ^ (1 / α)) a =
      ENNReal.ofReal (∫ t in Set.Iic c, weibullPDFReal α (θ ^ (1 / α)) t) := by
    simp_rw [weibullPDF_eq_ofReal]
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ weibullPDFReal_nonneg _ _ _)).symm
  rw [heq_Ioc, ← hIic, ← hcdf, cdf_eq_real, measureReal_def, weibullMeasure_def,
    withDensity_apply _ measurableSet_Iic, hlint,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun _ _ ↦
      weibullPDFReal_nonneg _ _ _)]

/-! ### Auxiliary functions `weibullH` and `weibullPhi`, monotonicity, and extrema -/

/-- Auxiliary function `h_κ(x) := log (κ * Γ(x)) / (x - 1)` (analyzed on `(1, ∞)`). -/
def weibullH (κ x : ℝ) : ℝ :=
  Real.log (κ * Real.Gamma x) / (x - 1)

/-- Definitional expansion of `weibullH`. -/
theorem weibullH_def (κ x : ℝ) :
    weibullH κ x = Real.log (κ * Real.Gamma x) / (x - 1) := rfl

/-- Auxiliary function `φ_κ(x) := (x - 1) * ψ(x) - log (κ * Γ(x))` (analyzed on `[1, ∞)`). -/
def weibullPhi (κ x : ℝ) : ℝ :=
  (x - 1) * Real.digamma x - Real.log (κ * Real.Gamma x)

/-- Definitional expansion of `weibullPhi`. -/
theorem weibullPhi_def (κ x : ℝ) :
    weibullPhi κ x = (x - 1) * Real.digamma x - Real.log (κ * Real.Gamma x) := rfl

/-- Change-of-variables identity `g_κ(α) = 1 - exp(-exp(h_κ(1 / α + 1)))` for `κ > 0, α > 0`. -/
theorem weibullMeanProb_eq_one_sub_exp_neg_exp_weibullH {κ α : ℝ} (hκ : 0 < κ) (hα : 0 < α) :
    weibullMeanProb κ α = 1 - Real.exp (-Real.exp (weibullH κ (1 / α + 1))) := by
  have hΓ : 0 < Real.Gamma (1 / α + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpos : 0 < κ * Real.Gamma (1 / α + 1) := by positivity
  rw [weibullMeanProb_def, weibullH_def, show (1 / α + 1 : ℝ) - 1 = 1 / α by ring,
    div_div_eq_mul_div, div_one, mul_comm (Real.log (κ * Real.Gamma (1 / α + 1))) α,
    Real.rpow_def_of_pos hpos, mul_comm (Real.log (κ * Real.Gamma (1 / α + 1))) α]

private theorem hasDerivAt_log_mul_Gamma {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log (κ * Real.Gamma t)) (Real.digamma x) x := by
  have hev : (fun t : ℝ ↦ Real.log (κ * Real.Gamma t)) =ᶠ[𝓝 x]
      fun t : ℝ ↦ Real.log κ + (Real.log ∘ Real.Gamma) t := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t (ht : 0 < t)
    exact Real.log_mul hκ.ne' (Real.Gamma_pos_of_pos ht).ne'
  have hΓ := Real.hasDerivAt_log_Gamma fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact (hΓ.const_add (Real.log κ)).congr_of_eventuallyEq hev

/-- Derivative of `weibullH κ` on `(1, ∞)`: `h_κ'(x) = φ_κ(x) / (x - 1)^2`. -/
theorem hasDerivAt_weibullH {κ x : ℝ} (hκ : 0 < κ) (hx : 1 < x) :
    HasDerivAt (weibullH κ) (weibullPhi κ x / (x - 1) ^ 2) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hnum := hasDerivAt_log_mul_Gamma hκ hx0
  have hden : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have hdiv := hnum.div hden hx1
  refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [weibullPhi_def, mul_one, mul_comm (Real.digamma x) (x - 1)]

private theorem hasDerivAt_digamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.digamma (Real.polygamma 1 x) x := by
  have hdiff := (Real.differentiableAt_polygamma 0 fun m hm ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt
  simpa only [funext Real.polygamma_zero, Real.polygamma_one] using hdiff

/-- Derivative of `weibullPhi κ` on `(0, ∞)`: `φ_κ'(x) = (x - 1) * ψ^{(1)}(x)`. -/
theorem hasDerivAt_weibullPhi {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x) :
    HasDerivAt (weibullPhi κ) ((x - 1) * Real.polygamma 1 x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have h2 := hasDerivAt_digamma_of_pos hx
  have h3 := hasDerivAt_log_mul_Gamma hκ hx
  have h := (h1.mul h2).sub h3
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  ring

/-- `weibullPhi κ` is continuous on `[1, ∞)` for `κ > 0`. -/
theorem continuousOn_weibullPhi_Ici {κ : ℝ} (hκ : 0 < κ) :
    ContinuousOn (weibullPhi κ) (Set.Ici 1) := by
  intro x (hx : 1 ≤ x)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  exact (hasDerivAt_weibullPhi hκ hx0).continuousAt.continuousWithinAt

/-- `weibullPhi κ` is strictly increasing on `[1, ∞)` for `κ > 0`. -/
theorem strictMonoOn_weibullPhi_Ici {κ : ℝ} (hκ : 0 < κ) :
    StrictMonoOn (weibullPhi κ) (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) (continuousOn_weibullPhi_Ici hκ) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  rw [(hasDerivAt_weibullPhi hκ hx0).deriv]
  have htri : 0 < Real.polygamma 1 x := by
    simpa using Real.neg_one_pow_mul_polygamma_pos (m := 1) le_rfl hx0
  exact mul_pos (sub_pos.mpr hx) htri

/-- Value of `weibullPhi κ` at `1`: `φ_κ(1) = -log κ`. -/
@[simp]
theorem weibullPhi_one (κ : ℝ) : weibullPhi κ 1 = -Real.log κ := by
  simp [weibullPhi_def, Real.Gamma_one]

/-- When `0 < κ ≤ 1`, `φ_κ(x) > 0` for all `x > 1`. -/
theorem weibullPhi_pos_of_le_one {κ x : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hx : 1 < x) :
    0 < weibullPhi κ x := by
  have h1 : 0 ≤ weibullPhi κ 1 := by
    rw [weibullPhi_one]
    exact neg_nonneg.mpr (Real.log_nonpos hκ.le hκ1)
  exact h1.trans_lt (strictMonoOn_weibullPhi_Ici hκ (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx)

/-- For `0 < κ ≤ 1`, `h_κ` is strictly increasing on `(1, ∞)`. -/
theorem strictMonoOn_weibullH_Ioi_of_le_one {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    StrictMonoOn (weibullH κ) (Set.Ioi 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1) (fun x hx ↦
    (hasDerivAt_weibullH hκ hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_weibullH hκ hx).deriv]
  exact div_pos (weibullPhi_pos_of_le_one hκ hκ1 hx) (sq_pos_of_pos (sub_pos.mpr hx))

/-- Limit `lim_{x → 1⁺} log(Γ(x)) / (x - 1) = -γ`. -/
theorem tendsto_log_Gamma_div_sub_one_nhdsGT_one :
    Tendsto (fun x : ℝ ↦ Real.log (Real.Gamma x) / (x - 1)) (𝓝[>] 1)
      (𝓝 (-Real.eulerMascheroniConstant)) := by
  have hderiv := Real.hasDerivAt_log_Gamma (x := 1) fun m hm ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hslope := hderiv.tendsto_slope
  rw [Real.digamma_one] at hslope
  have hlim : Tendsto (fun x : ℝ ↦ Real.log (Real.Gamma x) / (x - 1)) (𝓝[≠] 1)
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    refine hslope.congr fun x ↦ ?_
    simp [slope_def_field, Real.Gamma_one]
  exact hlim.mono_left (nhdsWithin_mono _ fun _ hx ↦ hx.ne')

/-- For `0 < κ < 1`, `lim_{x → 1⁺} h_κ(x) = -∞`. -/
theorem tendsto_weibullH_nhdsGT_one_of_lt_one {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    Tendsto (weibullH κ) (𝓝[>] 1) atBot := by
  have hsplit : weibullH κ =ᶠ[𝓝[>] 1]
      fun x : ℝ ↦ Real.log (Real.Gamma x) / (x - 1) + Real.log κ / (x - 1) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    have hΓ : 0 < Real.Gamma x := Real.Gamma_pos_of_pos (zero_lt_one.trans hx)
    rw [weibullH_def, Real.log_mul hκ.ne' hΓ.ne', add_div, add_comm]
  rw [tendsto_congr' hsplit]
  have hsub_lim : Tendsto (fun x : ℝ ↦ x - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousWithinAt (fun x : ℝ ↦ x - 1) (Set.Ioi 1) 1 :=
        continuousWithinAt_id.sub continuousWithinAt_const
      simpa [sub_self] using hc.tendsto
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
      exact sub_pos.mpr hx
  have hinv : Tendsto (fun x : ℝ ↦ (x - 1)⁻¹) (𝓝[>] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub_lim
  have hlog_neg : Real.log κ < 0 := Real.log_neg hκ hκ1
  have hbot : Tendsto (fun x : ℝ ↦ Real.log κ / (x - 1)) (𝓝[>] 1) atBot := by
    simpa [div_eq_mul_inv] using hinv.const_mul_atTop_of_neg hlog_neg
  exact tendsto_log_Gamma_div_sub_one_nhdsGT_one.add_atBot hbot

/-- For `0 < κ < 1`, the image of `(1, ∞)` under `h_κ` is unbounded below. -/
theorem not_bddBelow_weibullH_image_of_lt_one {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    ¬ BddBelow (weibullH κ '' Set.Ioi 1) := by
  rintro ⟨M, hM⟩
  have hev := (tendsto_weibullH_nhdsGT_one_of_lt_one hκ hκ1).eventually (eventually_lt_atBot M)
  obtain ⟨x, hxM, hx1⟩ := (hev.and self_mem_nhdsWithin).exists
  exact (hM ⟨x, hx1, rfl⟩).not_gt hxM

/-- For `0 < κ < 1` in `EReal`, `inf_{x ∈ (1, ∞)} h_κ(x) = lim_{x → 1⁺} h_κ(x) = -∞`. -/
theorem sInf_ereal_weibullH_image_of_lt_one {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    sInf ((fun x : ℝ ↦ (weibullH κ x : EReal)) '' Set.Ioi 1) = ⊥ ∧
      Tendsto (fun x : ℝ ↦ (weibullH κ x : EReal)) (𝓝[>] 1) (𝓝 ⊥) := by
  refine ⟨sInf_eq_bot.mpr fun a ha ↦ ?_, EReal.tendsto_coe_nhds_bot_iff.mpr
    (tendsto_weibullH_nhdsGT_one_of_lt_one hκ hκ1)⟩
  cases a with
  | bot => exact False.elim (ha.ne rfl)
  | top => exact ⟨(weibullH κ 2 : EReal), ⟨2, by norm_num, rfl⟩, EReal.coe_lt_top _⟩
  | coe r =>
    have hev := (tendsto_weibullH_nhdsGT_one_of_lt_one hκ hκ1).eventually (eventually_lt_atBot r)
    obtain ⟨x, hxr, hx1⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨(weibullH κ x : EReal), ⟨x, hx1, rfl⟩, EReal.coe_lt_coe_iff.mpr hxr⟩

/-- For `κ = 1`, `lim_{x → 1⁺} h_1(x) = -γ`. -/
theorem tendsto_weibullH_one_nhdsGT_one :
    Tendsto (weibullH 1) (𝓝[>] 1) (𝓝 (-Real.eulerMascheroniConstant)) := by
  refine tendsto_log_Gamma_div_sub_one_nhdsGT_one.congr' ?_
  filter_upwards with x
  simp [weibullH_def]

/-- For `κ = 1`, `-γ` is the greatest lower bound of `h_1` on `(1, ∞)`. -/
theorem isGLB_weibullH_one_image :
    IsGLB (weibullH 1 '' Set.Ioi 1) (-Real.eulerMascheroniConstant) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, (hx : 1 < x), rfl⟩
    refine le_of_tendsto (f := weibullH 1) (a := -Real.eulerMascheroniConstant)
      tendsto_weibullH_one_nhdsGT_one ?_
    filter_upwards [Ioo_mem_nhdsGT hx] with y hy
    exact (strictMonoOn_weibullH_Ioi_of_le_one one_pos le_rfl hy.1 hx hy.2).le
  · intro b hb
    refine ge_of_tendsto (f := weibullH 1) (a := -Real.eulerMascheroniConstant)
      tendsto_weibullH_one_nhdsGT_one ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    exact hb ⟨x, hx, rfl⟩

/-- For `κ = 1`, `sInf (h_1 '' (1, ∞)) = -γ`. -/
theorem sInf_weibullH_one_image :
    sInf (weibullH 1 '' Set.Ioi 1) = -Real.eulerMascheroniConstant :=
  isGLB_weibullH_one_image.csInf_eq ⟨_, ⟨2, by norm_num, rfl⟩⟩

/-- Asymptotic growth `lim_{x → ∞} φ_κ(x) = +∞` for `κ > 0`. -/
theorem tendsto_weibullPhi_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (weibullPhi κ) atTop atTop := by
  have hlin : Tendsto (fun x : ℝ ↦ (7 / 8 : ℝ) * x -
      (1 + Real.log (2 * Real.pi) / 2 + Real.log κ + (1 / 2 : ℝ) * Real.log 4 + 1))
      atTop atTop :=
    tendsto_atTop_add_const_right atTop _
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 7 / 8))
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hΓpos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx0
  have hdig : Real.log x - 1 / x ≤ Real.digamma x := by
    have h := (abs_le.mp (Real.abs_digamma_sub_log_le hx0)).1
    linarith
  have hst := Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hx0
  have hlogΓ : Real.log (Real.Gamma x) <
      (x - 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2 + 1 / (12 * x) := by
    have hlt := Real.log_lt_log hΓpos hst
    have h2pi : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hrpow : 0 < x ^ (x - 1 / 2) := Real.rpow_pos_of_pos hx0 _
    rw [Real.log_mul (mul_pos (mul_pos h2pi hrpow) (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_mul (mul_pos h2pi hrpow).ne' (Real.exp_pos _).ne',
      Real.log_mul h2pi.ne' hrpow.ne',
      Real.log_sqrt (by positivity), Real.log_rpow hx0, Real.log_exp, Real.log_exp] at hlt
    linarith
  have hlogx : Real.log x ≤ x / 4 + Real.log 4 := by
    have h4 : 0 < x / 4 := by positivity
    have hle := Real.log_le_sub_one_of_pos h4
    rw [Real.log_div hx0.ne' (by norm_num : (4 : ℝ) ≠ 0)] at hle
    linarith
  have hinv1 : 1 / x ≤ 1 := div_le_one_of_le₀ (by linarith) hx0.le
  have hinv12 : 1 / (12 * x) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  rw [weibullPhi_def, Real.log_mul hκ.ne' hΓpos.ne']
  have hmul_dig : (x - 1) * (Real.log x - 1 / x) ≤ (x - 1) * Real.digamma x :=
    mul_le_mul_of_nonneg_left hdig (sub_nonneg.mpr hx1)
  have hsimp : (x - 1) * (Real.log x - 1 / x) =
      (x - 1 / 2) * Real.log x - (1 / 2) * Real.log x - 1 + 1 / x := by
    field_simp [hx0.ne']
    ring
  have hdig_ge : (x - 1 / 2) * Real.log x - (1 / 2) * Real.log x - 1 ≤
      (x - 1) * Real.digamma x := by
    have h1x : 0 ≤ 1 / x := by positivity
    linarith
  have hsub_ge : (7 / 8 : ℝ) * x - (1 / 2 : ℝ) * Real.log 4 ≤ x - (1 / 2 : ℝ) * Real.log x := by
    linarith
  linarith

/-- For `κ > 1`, `φ_κ` has a unique zero in `(1, ∞)`. -/
theorem existsUnique_weibullPhi_eq_zero {κ : ℝ} (hκ : 1 < κ) :
    ∃! x₀ ∈ Set.Ioi (1 : ℝ), weibullPhi κ x₀ = 0 := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have h1 : weibullPhi κ 1 < 0 := by
    rw [weibullPhi_one]
    exact neg_lt_zero.mpr (Real.log_pos hκ)
  obtain ⟨b, hb2, hbpos⟩ :=
    ((eventually_ge_atTop (2 : ℝ)).and
      ((tendsto_weibullPhi_atTop hκ0).eventually_gt_atTop 0)).exists
  have hb1 : 1 < b := lt_of_lt_of_le one_lt_two hb2
  have hcont : ContinuousOn (weibullPhi κ) (Set.Icc 1 b) :=
    (continuousOn_weibullPhi_Ici hκ0).mono Set.Icc_subset_Ici_self
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc hb1.le hcont ⟨h1.le, hbpos.le⟩
  have hx₀_gt : 1 < x₀ := by
    refine lt_of_le_of_ne hx₀_mem.1 ?_
    rintro rfl
    linarith
  refine ⟨x₀, ⟨hx₀_gt, hx₀_eq⟩, fun y ⟨hy1, hy0⟩ ↦ ?_⟩
  rcases lt_trichotomy y x₀ with hlt | rfl | hgt
  · have := strictMonoOn_weibullPhi_Ici hκ0 (mem_Ici.mpr hy1.le) (mem_Ici.mpr hx₀_gt.le) hlt
    linarith
  · rfl
  · have := strictMonoOn_weibullPhi_Ici hκ0 (mem_Ici.mpr hx₀_gt.le) (mem_Ici.mpr hy1.le) hgt
    linarith

/-- The unique zero `x₀(κ) ∈ (1, ∞)` of `φ_κ` when `κ > 1` (totalized to `2` for `κ ≤ 1`). -/
def weibullRoot (κ : ℝ) : ℝ :=
  if h : 1 < κ then Classical.choose (existsUnique_weibullPhi_eq_zero h).exists else 2

/-- For `κ > 1`, `1 < weibullRoot κ`. -/
theorem one_lt_weibullRoot {κ : ℝ} (hκ : 1 < κ) : 1 < weibullRoot κ := by
  rw [weibullRoot]
  split_ifs
  exact (Classical.choose_spec (existsUnique_weibullPhi_eq_zero hκ).exists).1

/-- For `κ > 1`, `weibullPhi κ (weibullRoot κ) = 0`. -/
@[simp]
theorem weibullPhi_weibullRoot {κ : ℝ} (hκ : 1 < κ) : weibullPhi κ (weibullRoot κ) = 0 := by
  rw [weibullRoot]
  split_ifs
  exact (Classical.choose_spec (existsUnique_weibullPhi_eq_zero hκ).exists).2

/-- Any zero `x > 1` of `weibullPhi κ` (`κ > 1`) equals `weibullRoot κ`. -/
theorem weibullRoot_eq_of_eq_zero {κ x : ℝ} (hκ : 1 < κ) (hx : 1 < x) (hφ : weibullPhi κ x = 0) :
    x = weibullRoot κ :=
  (existsUnique_weibullPhi_eq_zero hκ).unique ⟨hx, hφ⟩
    ⟨one_lt_weibullRoot hκ, weibullPhi_weibullRoot hκ⟩

/-- For `κ > 1`, `weibullH κ` is strictly decreasing on `(1, x₀(κ)]` and strictly increasing on
`[x₀(κ), ∞)`. -/
theorem strictAntiOn_weibullH_Ioc {κ : ℝ} (hκ : 1 < κ) :
    StrictAntiOn (weibullH κ) (Set.Ioc 1 (weibullRoot κ)) := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hcont : ContinuousOn (weibullH κ) (Set.Ioc 1 (weibullRoot κ)) := fun x hx ↦
    (hasDerivAt_weibullH hκ0 hx.1).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioc 1 (weibullRoot κ)) hcont fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_weibullH hκ0 hx.1).deriv]
  have hφ : weibullPhi κ x < 0 := by
    rw [← weibullPhi_weibullRoot hκ]
    exact strictMonoOn_weibullPhi_Ici hκ0 (mem_Ici.mpr hx.1.le)
      (mem_Ici.mpr (one_lt_weibullRoot hκ).le) hx.2
  exact div_neg_of_neg_of_pos hφ (sq_pos_of_pos (sub_pos.mpr hx.1))

/-- For `κ > 1`, `weibullH κ` is strictly increasing on `[x₀(κ), ∞)`. -/
theorem strictMonoOn_weibullH_Ici {κ : ℝ} (hκ : 1 < κ) :
    StrictMonoOn (weibullH κ) (Set.Ici (weibullRoot κ)) := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hroot : 1 < weibullRoot κ := one_lt_weibullRoot hκ
  have hcont : ContinuousOn (weibullH κ) (Set.Ici (weibullRoot κ)) := fun x hx ↦
    (hasDerivAt_weibullH hκ0 (hroot.trans_le hx)).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ici (weibullRoot κ)) hcont fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx1 : 1 < x := hroot.trans hx
  rw [(hasDerivAt_weibullH hκ0 hx1).deriv]
  have hφ : 0 < weibullPhi κ x := by
    rw [← weibullPhi_weibullRoot hκ]
    exact strictMonoOn_weibullPhi_Ici hκ0 (mem_Ici.mpr hroot.le) (mem_Ici.mpr hx1.le) hx
  exact div_pos hφ (sq_pos_of_pos (sub_pos.mpr hx1))

/-- For `κ > 1`, `h_κ` attains its unique global minimum on `(1, ∞)` at `x₀(κ) = weibullRoot κ`. -/
theorem isLeast_weibullH_image {κ : ℝ} (hκ : 1 < κ) :
    IsLeast (weibullH κ '' Set.Ioi 1) (weibullH κ (weibullRoot κ)) := by
  refine ⟨⟨weibullRoot κ, one_lt_weibullRoot hκ, rfl⟩, ?_⟩
  rintro _ ⟨x, (hx : 1 < x), rfl⟩
  rcases le_total x (weibullRoot κ) with hle | hge
  · exact (strictAntiOn_weibullH_Ioc hκ).antitoneOn
      ⟨hx, hle⟩ ⟨one_lt_weibullRoot hκ, le_rfl⟩ hle
  · exact (strictMonoOn_weibullH_Ici hκ).monotoneOn
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr hge) hge

/-- Strict uniqueness of the minimizer of `weibullH κ` on `(1, ∞)` for `κ > 1`. -/
theorem weibullH_strictMin_of_one_lt {κ x : ℝ} (hκ : 1 < κ) (hx : 1 < x)
    (hne : x ≠ weibullRoot κ) :
    weibullH κ (weibullRoot κ) < weibullH κ x := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictAntiOn_weibullH_Ioc hκ ⟨hx, hlt.le⟩ ⟨one_lt_weibullRoot hκ, le_rfl⟩ hlt
  · exact strictMonoOn_weibullH_Ici hκ (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt

/-- Minimizing Weibull shape parameter `α₀(κ) := 1 / (x₀(κ) - 1)` for `κ > 1`. -/
def weibullMinShape (κ : ℝ) : ℝ :=
  1 / (weibullRoot κ - 1)

/-- Definitional expansion of `weibullMinShape`. -/
theorem weibullMinShape_def (κ : ℝ) : weibullMinShape κ = 1 / (weibullRoot κ - 1) := rfl

/-- For `κ > 1`, `0 < weibullMinShape κ`. -/
theorem weibullMinShape_pos {κ : ℝ} (hκ : 1 < κ) : 0 < weibullMinShape κ :=
  div_pos one_pos (sub_pos.mpr (one_lt_weibullRoot hκ))

private theorem one_div_add_one_weibullMinShape {κ : ℝ} (hκ : 1 < κ) :
    1 / weibullMinShape κ + 1 = weibullRoot κ := by
  have h : weibullRoot κ - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_weibullRoot hκ).ne'
  rw [weibullMinShape_def]
  field_simp [h]
  ring

private theorem strictMono_one_sub_exp_neg_exp :
    StrictMono (fun y : ℝ ↦ 1 - Real.exp (-Real.exp y)) := fun _ _ h ↦
  sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg (Real.exp_lt_exp.mpr h))) 1

/-- For `0 < κ ≤ 1`, `g_κ` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_weibullMeanProb_Ioi_of_le_one {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    StrictAntiOn (weibullMeanProb κ) (Set.Ioi 0) := by
  intro α₁ (hα₁ : 0 < α₁) α₂ (hα₂ : 0 < α₂) hlt
  rw [weibullMeanProb_eq_one_sub_exp_neg_exp_weibullH hκ hα₁,
    weibullMeanProb_eq_one_sub_exp_neg_exp_weibullH hκ hα₂]
  refine strictMono_one_sub_exp_neg_exp ?_
  have hx : 1 / α₂ + 1 < 1 / α₁ + 1 := by
    linarith [one_div_lt_one_div_of_lt hα₁ hlt]
  exact strictMonoOn_weibullH_Ioi_of_le_one hκ hκ1
    (lt_add_of_pos_left 1 (one_div_pos.mpr hα₂))
    (lt_add_of_pos_left 1 (one_div_pos.mpr hα₁)) hx

private theorem tendsto_one_div_add_one_atTop :
    Tendsto (fun α : ℝ ↦ 1 / α + 1) atTop (𝓝[>] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).add_const 1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    exact lt_add_of_pos_left 1 (one_div_pos.mpr hα)

/-- For `0 < κ < 1`, `lim_{α → ∞} g_κ(α) = 0`. -/
theorem tendsto_weibullMeanProb_atTop_of_lt_one {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    Tendsto (weibullMeanProb κ) atTop (𝓝 0) := by
  have hev : weibullMeanProb κ =ᶠ[atTop]
      fun α : ℝ ↦ 1 - Real.exp (-Real.exp (weibullH κ (1 / α + 1))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    exact weibullMeanProb_eq_one_sub_exp_neg_exp_weibullH hκ hα
  rw [tendsto_congr' hev]
  have hh := (tendsto_weibullH_nhdsGT_one_of_lt_one hκ hκ1).comp tendsto_one_div_add_one_atTop
  have hexp1 : Tendsto (fun α : ℝ ↦ Real.exp (weibullH κ (1 / α + 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hh
  have hexp2 : Tendsto (fun α : ℝ ↦ Real.exp (-Real.exp (weibullH κ (1 / α + 1)))) atTop (𝓝 1) := by
    have hcomp := Real.continuous_exp.continuousAt.tendsto.comp hexp1.neg
    simpa only [Function.comp_def, neg_zero, Real.exp_zero] using hcomp
  simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp2

/-- For `0 < κ < 1`, `inf_{α ∈ (0, ∞)} g_κ(α) = 0`. -/
theorem isGLB_weibullMeanProb_of_lt_one {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    IsGLB (weibullMeanProb κ '' Set.Ioi 0) 0 := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨α, (hα : 0 < α), rfl⟩
    refine le_of_tendsto (f := weibullMeanProb κ) (a := (0 : ℝ))
      (tendsto_weibullMeanProb_atTop_of_lt_one hκ hκ1) ?_
    filter_upwards [eventually_ge_atTop α] with β hβ
    exact (strictAntiOn_weibullMeanProb_Ioi_of_le_one hκ hκ1.le).antitoneOn hα (hα.trans_le hβ) hβ
  · intro b hb
    refine ge_of_tendsto (f := weibullMeanProb κ) (a := (0 : ℝ))
      (tendsto_weibullMeanProb_atTop_of_lt_one hκ hκ1) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    exact hb ⟨α, hα, rfl⟩

/-- For `0 < κ < 1`, `sInf (g_κ '' (0, ∞)) = 0`. -/
theorem sInf_weibullMeanProb_of_lt_one {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    sInf (weibullMeanProb κ '' Set.Ioi 0) = 0 :=
  (isGLB_weibullMeanProb_of_lt_one hκ hκ1).csInf_eq ⟨_, ⟨1, one_pos, rfl⟩⟩

/-- For `κ = 1`, `lim_{α → ∞} g_1(α) = 1 - exp(-exp(-γ))`. -/
theorem tendsto_weibullMeanProb_one_atTop :
    Tendsto (weibullMeanProb 1) atTop
      (𝓝 (1 - Real.exp (-Real.exp (-Real.eulerMascheroniConstant)))) := by
  have hev : weibullMeanProb 1 =ᶠ[atTop]
      fun α : ℝ ↦ 1 - Real.exp (-Real.exp (weibullH 1 (1 / α + 1))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    exact weibullMeanProb_eq_one_sub_exp_neg_exp_weibullH one_pos hα
  rw [tendsto_congr' hev]
  have hh := tendsto_weibullH_one_nhdsGT_one.comp tendsto_one_div_add_one_atTop
  have hexp1 := Real.continuous_exp.continuousAt.tendsto.comp hh
  have hexp2 := Real.continuous_exp.continuousAt.tendsto.comp hexp1.neg
  exact (tendsto_const_nhds (x := (1 : ℝ))).sub hexp2

/-- For `κ = 1`, `inf_{α ∈ (0, ∞)} g_1(α) = 1 - exp(-exp(-γ))`. -/
theorem isGLB_weibullMeanProb_one :
    IsGLB (weibullMeanProb 1 '' Set.Ioi 0)
      (1 - Real.exp (-Real.exp (-Real.eulerMascheroniConstant))) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨α, (hα : 0 < α), rfl⟩
    refine le_of_tendsto (f := weibullMeanProb 1)
      (a := 1 - Real.exp (-Real.exp (-Real.eulerMascheroniConstant)))
      tendsto_weibullMeanProb_one_atTop ?_
    filter_upwards [eventually_ge_atTop α] with β hβ
    exact (strictAntiOn_weibullMeanProb_Ioi_of_le_one one_pos le_rfl).antitoneOn
      hα (hα.trans_le hβ) hβ
  · intro b hb
    refine ge_of_tendsto (f := weibullMeanProb 1)
      (a := 1 - Real.exp (-Real.exp (-Real.eulerMascheroniConstant)))
      tendsto_weibullMeanProb_one_atTop ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    exact hb ⟨α, hα, rfl⟩

/-- For `κ = 1`, `sInf (g_1 '' (0, ∞)) = 1 - exp(-exp(-γ))`. -/
theorem sInf_weibullMeanProb_one :
    sInf (weibullMeanProb 1 '' Set.Ioi 0) =
      1 - Real.exp (-Real.exp (-Real.eulerMascheroniConstant)) :=
  isGLB_weibullMeanProb_one.csInf_eq ⟨_, ⟨1, one_pos, rfl⟩⟩

/-- For `κ > 1`, `g_κ` attains its global minimum on `(0, ∞)` at `α₀(κ) = 1 / (x₀(κ) - 1)`. -/
theorem isLeast_weibullMeanProb_of_one_lt {κ : ℝ} (hκ : 1 < κ) :
    IsLeast (weibullMeanProb κ '' Set.Ioi 0) (weibullMeanProb κ (weibullMinShape κ)) := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hα₀ : 0 < weibullMinShape κ := weibullMinShape_pos hκ
  refine ⟨⟨weibullMinShape κ, hα₀, rfl⟩, ?_⟩
  rintro _ ⟨α, (hα : 0 < α), rfl⟩
  rw [weibullMeanProb_eq_one_sub_exp_neg_exp_weibullH hκ0 hα₀,
    weibullMeanProb_eq_one_sub_exp_neg_exp_weibullH hκ0 hα, one_div_add_one_weibullMinShape hκ]
  exact strictMono_one_sub_exp_neg_exp.monotone
    ((isLeast_weibullH_image hκ).2 ⟨1 / α + 1, lt_add_of_pos_left 1 (one_div_pos.mpr hα), rfl⟩)

/-- Strict uniqueness of the minimizer of `weibullMeanProb κ` on `(0, ∞)` for `κ > 1`. -/
theorem weibullMeanProb_strictMin_of_one_lt {κ α : ℝ} (hκ : 1 < κ) (hα : 0 < α)
    (hne : α ≠ weibullMinShape κ) :
    weibullMeanProb κ (weibullMinShape κ) < weibullMeanProb κ α := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hα₀ : 0 < weibullMinShape κ := weibullMinShape_pos hκ
  rw [weibullMeanProb_eq_one_sub_exp_neg_exp_weibullH hκ0 hα₀,
    weibullMeanProb_eq_one_sub_exp_neg_exp_weibullH hκ0 hα, one_div_add_one_weibullMinShape hκ]
  refine strictMono_one_sub_exp_neg_exp (weibullH_strictMin_of_one_lt hκ
    (lt_add_of_pos_left 1 (one_div_pos.mpr hα)) ?_)
  intro heq
  apply hne
  have hsub : 1 / α = weibullRoot κ - 1 := by linarith
  have h1 : α = 1 / (weibullRoot κ - 1) := by
    have hr : weibullRoot κ - 1 ≠ 0 := (sub_pos.mpr (one_lt_weibullRoot hκ)).ne'
    field_simp [hα.ne', hr] at hsub ⊢
    linarith
  rwa [← weibullMinShape_def] at h1

/-! ### Measure-level formulations on `weibullMeasure` and joint non-vacuity witnesses -/

/-- For fixed `θ > 0` and `0 < κ < 1`, the infimum over `α ∈ (0, ∞)` of
`P(X_α ≤ κ E[X_α])` is `0`. -/
theorem isGLB_measureReal_le_mul_integral_weibull_of_lt_one {θ κ : ℝ} (hθ : 0 < θ)
    (hκ : 0 < κ) (hκ1 : κ < 1) :
    IsGLB ((fun α : ℝ ↦ (weibullMeasure α (θ ^ (1 / α))).real
      {x | x ≤ κ * ∫ y, y ∂weibullMeasure α (θ ^ (1 / α))}) '' Set.Ioi 0) 0 := by
  have heq : (fun α : ℝ ↦ (weibullMeasure α (θ ^ (1 / α))).real
      {x | x ≤ κ * ∫ y, y ∂weibullMeasure α (θ ^ (1 / α))}) '' Set.Ioi 0 =
      weibullMeanProb κ '' Set.Ioi 0 := by
    ext y
    constructor <;> rintro ⟨α, hα, rfl⟩ <;> refine ⟨α, hα, ?_⟩
    · simpa only [id] using (measureReal_le_mul_integral_weibullMeasure hα hθ hκ
        (HasLaw.id (μ := weibullMeasure α (θ ^ (1 / α))))).symm
    · simpa only [id] using measureReal_le_mul_integral_weibullMeasure hα hθ hκ
        (HasLaw.id (μ := weibullMeasure α (θ ^ (1 / α))))
  rw [heq]
  exact isGLB_weibullMeanProb_of_lt_one hκ hκ1

/-- For fixed `θ > 0` and `κ = 1`, the infimum over `α ∈ (0, ∞)` of
`P(X_α ≤ E[X_α])` is `1 - exp(-exp(-γ))`. -/
theorem isGLB_measureReal_le_mul_integral_weibull_one {θ : ℝ} (hθ : 0 < θ) :
    IsGLB ((fun α : ℝ ↦ (weibullMeasure α (θ ^ (1 / α))).real
      {x | x ≤ ∫ y, y ∂weibullMeasure α (θ ^ (1 / α))}) '' Set.Ioi 0)
      (1 - Real.exp (-Real.exp (-Real.eulerMascheroniConstant))) := by
  have heq : (fun α : ℝ ↦ (weibullMeasure α (θ ^ (1 / α))).real
      {x | x ≤ ∫ y, y ∂weibullMeasure α (θ ^ (1 / α))}) '' Set.Ioi 0 =
      weibullMeanProb 1 '' Set.Ioi 0 := by
    ext y
    constructor <;> rintro ⟨α, hα, rfl⟩ <;> refine ⟨α, hα, ?_⟩
    · simpa only [id, one_mul] using
        (measureReal_le_mul_integral_weibullMeasure hα hθ one_pos
          (HasLaw.id (μ := weibullMeasure α (θ ^ (1 / α))))).symm
    · simpa only [id, one_mul] using
        measureReal_le_mul_integral_weibullMeasure hα hθ one_pos
          (HasLaw.id (μ := weibullMeasure α (θ ^ (1 / α))))
  rw [heq]
  exact isGLB_weibullMeanProb_one

/-- For fixed `θ > 0` and `κ > 1`, `P(X_α ≤ κ E[X_α])` attains its minimum over `α ∈ (0, ∞)` at
`α₀(κ) = weibullMinShape κ`. -/
theorem isLeast_measureReal_le_mul_integral_weibull_of_one_lt {θ κ : ℝ} (hθ : 0 < θ)
    (hκ : 1 < κ) :
    IsLeast ((fun α : ℝ ↦ (weibullMeasure α (θ ^ (1 / α))).real
      {x | x ≤ κ * ∫ y, y ∂weibullMeasure α (θ ^ (1 / α))}) '' Set.Ioi 0)
      (weibullMeanProb κ (weibullMinShape κ)) := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have heq : (fun α : ℝ ↦ (weibullMeasure α (θ ^ (1 / α))).real
      {x | x ≤ κ * ∫ y, y ∂weibullMeasure α (θ ^ (1 / α))}) '' Set.Ioi 0 =
      weibullMeanProb κ '' Set.Ioi 0 := by
    ext y
    constructor <;> rintro ⟨α, hα, rfl⟩ <;> refine ⟨α, hα, ?_⟩
    · simpa only [id] using (measureReal_le_mul_integral_weibullMeasure hα hθ hκ0
        (HasLaw.id (μ := weibullMeasure α (θ ^ (1 / α))))).symm
    · simpa only [id] using measureReal_le_mul_integral_weibullMeasure hα hθ hκ0
        (HasLaw.id (μ := weibullMeasure α (θ ^ (1 / α))))
  rw [heq]
  exact isLeast_weibullMeanProb_of_one_lt hκ

/-- Intended-domain witness at `α = 1, θ = 2, κ = 1`: `weibullMeasure 1 2` is an exponential law
with `P(X ≤ E[X]) = 1 - exp(-1)`. -/
theorem weibull_witness_one_two :
    (weibullMeasure 1 2).real {x | x ≤ ∫ y, y ∂weibullMeasure 1 2} = 1 - Real.exp (-1) := by
  have h := measureReal_le_mul_integral_weibullMeasure (α := 1) (θ := 2) (κ := 1)
    one_pos two_pos one_pos (HasLaw.id (μ := weibullMeasure 1 (2 ^ (1 / (1 : ℝ)))))
  simp only [id, div_one, Real.rpow_one, one_mul] at h
  rw [h, weibullMeanProb_def]
  norm_num

/-- Intended-domain witness for `κ = 2 > 1`: `0 < α₀(2)` and
`φ_2(1 / α₀(2) + 1) = φ_2(x₀(2)) = 0`. -/
theorem weibull_witness_one_lt :
    0 < weibullMinShape 2 ∧ weibullPhi 2 (weibullRoot 2) = 0 ∧
      weibullPhi 2 (1 / weibullMinShape 2 + 1) = 0 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  exact ⟨weibullMinShape_pos h2, weibullPhi_weibullRoot h2,
    by rw [one_div_add_one_weibullMinShape h2, weibullPhi_weibullRoot h2]⟩

end

end Papers.arxiv_2305_02114
