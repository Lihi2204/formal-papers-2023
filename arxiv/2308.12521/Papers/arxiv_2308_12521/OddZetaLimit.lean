module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yayun Wu, "The generalized Bernoulli
   numbers and its relation with the Riemann zeta function at odd-integer arguments",
   arXiv:2308.12521, https://arxiv.org/abs/2308.12521. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12521.OddZetaResidue

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Contour Limits and Integral Representations for Odd Riemann Zeta Values

Takes the contour limit $\varepsilon \to 0^+$ and $n \to \infty$ ($R_n = 2 n \pi$) on
`indentedRectBoundary` to prove the grouped real-line and half-line integral formulas for
$\zeta(m)$ at odd $m \ge 3$ and explicit evaluations at $m = 3, 5, 7$.

## Main definitions

* `Papers.arxiv_2308_12521.partialFracKernel` — kernel $\sum w_l^{\mathrm{std}} / (e^z + 1)^l$.
* `Papers.arxiv_2308_12521.realPartialFracIntegrand` — real integrand $G_m(u) / u$.
* `Papers.arxiv_2308_12521.symmIntegrand` — symmetrized integrand on $\mathbb{R}$.

## Main results

* `partialFracKernel_zero`, `partialFracKernel_neg`, `realPartialFracIntegrand_even`,
  `realPartialFracIntegrand_eq_symmIntegrand` — vanishing at $0$, odd/even parity, and symmetry.
* `integrable_realPartialFracIntegrand`, `integrableOn_Ioi_symmIntegrand`,
  `integrableOn_Ioi_eq23_integrand` — integrability via `dslope` and exponential decay.
* `odd_zeta_integral_eq_real`, `odd_zeta_eq_integral_Ioi` — odd-zeta integral representations.
* `eq_4`, `lemma_2_1`, `repaired_eq_5`, `theorem_4_1_zeta_five`, `theorem_4_1_zeta_seven` —
  explicit integral formulas for $\zeta(3)$, $\zeta(5)$, and $\zeta(7)$.

## Source correspondence

Formalizes
`Generalized_Bernoulli_numbers_and__Riemann_zeta_function.tex`
(`arXiv:2308.12521`):
* Section 2, Lemma 2.1, Eq. (4) (L83--115) and repaired Eq. (5) (L130):
  `eq_4`, `lemma_2_1`, `repaired_eq_5`.
* Section 3.2, limit of Eq. (22) (L290--297) and Eq. (23) (L301):
  `odd_zeta_integral_eq_real`, `odd_zeta_eq_integral_Ioi`.
* Section 4, Theorem 4.1(1)--(2) (L325--337): `theorem_4_1_zeta_five`, `theorem_4_1_zeta_seven`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2308_12521/ErrataCounterexamples.lean`:
* Lemma 2.1 proof (L109) states a false top-edge bound $O(1 / (R_n e^{R_n}))$; we use the valid
  integrable bound $C_2 e^{-|x|}$ along $z = x + i R_n$ and `outerEdgesIntegral_norm_le`.
* Eq. (5) (L130), display above Eq. (23) (L296), Eq. (23) (L301), and Theorem 4.1(1)--(2)
  (L328, L334) place the sum outside the improper integral (and Theorem 4.1 writes ${\rm d}z$
  instead of ${\rm d}u$); here sums are grouped inside Bochner integrals over `ℝ` and `Ioi 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_12521

open Complex Filter Finset MeasureTheory Metric Set Topology
open scoped Interval

/-! ### 1. Kernel, real integrand, parity, and symmetry -/

section KernelAndParity

/-- The complex partial-fraction kernel $\sum_{l=1}^m w^{\mathrm{std}}_l / (e^z + 1)^l$. -/
def partialFracKernel (m : ℕ) (z : ℂ) : ℂ :=
  ∑ l ∈ Finset.Icc 1 m, (wStd m l : ℂ) / (Complex.exp z + 1) ^ l

/-- Definitional formula for `partialFracKernel`. -/
theorem partialFracKernel_def (m : ℕ) (z : ℂ) :
    partialFracKernel m z =
      ∑ l ∈ Finset.Icc 1 m, (wStd m l : ℂ) / (Complex.exp z + 1) ^ l := by rfl

/-- The real-line grouped partial-fraction integrand
$(\sum_{l=1}^m w^{\mathrm{std}}_l / (e^u + 1)^l) / u$. -/
def realPartialFracIntegrand (m : ℕ) (u : ℝ) : ℝ :=
  (∑ l ∈ Finset.Icc 1 m, (wStd m l : ℝ) / (Real.exp u + 1) ^ l) / u

/-- Definitional formula for `realPartialFracIntegrand`. -/
theorem realPartialFracIntegrand_def (m : ℕ) (u : ℝ) :
    realPartialFracIntegrand m u =
      (∑ l ∈ Finset.Icc 1 m, (wStd m l : ℝ) / (Real.exp u + 1) ^ l) / u := by rfl

/-- The symmetrized partial-fraction integrand on $\mathbb{R}$. -/
def symmIntegrand (m : ℕ) (u : ℝ) : ℝ :=
  (∑ l ∈ Finset.Icc 1 m, ∑ p ∈ Finset.range l,
    (wStd m l : ℝ) * (1 - Real.exp u) * Real.exp (u * (p : ℝ)) / (Real.exp u + 1) ^ l) /
    (2 * u)

/-- Definitional formula for `symmIntegrand`. -/
theorem symmIntegrand_def (m : ℕ) (u : ℝ) :
    symmIntegrand m u =
      (∑ l ∈ Finset.Icc 1 m, ∑ p ∈ Finset.range l,
        (wStd m l : ℝ) * (1 - Real.exp u) * Real.exp (u * (p : ℝ)) / (Real.exp u + 1) ^ l) /
        (2 * u) := by rfl

/-- On real inputs, `partialFracKernel m u / u` coincides with `realPartialFracIntegrand m u`. -/
theorem partialFracKernel_div_real (m : ℕ) (u : ℝ) :
    partialFracKernel m (u : ℂ) / (u : ℂ) = (realPartialFracIntegrand m u : ℂ) := by
  rw [partialFracKernel_def, realPartialFracIntegrand_def]; push_cast; rfl

private lemma realPartialFracIntegrand_eq_sum (m : ℕ) (u : ℝ) :
    realPartialFracIntegrand m u =
      ∑ l ∈ Finset.Icc 1 m, (wStd m l : ℝ) / (u * (Real.exp u + 1) ^ l) := by
  rw [realPartialFracIntegrand_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [div_div, mul_comm ((Real.exp u + 1) ^ l) u]

/-- Vanishing of `partialFracKernel m 0` for every odd $m \ge 3$. -/
theorem partialFracKernel_zero {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    partialFracKernel m 0 = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n + 1 := ⟨m / 2, by omega⟩
  have hq := congrArg (Rat.cast (K := ℂ)) (sum_wStd_div_two_pow_odd n (by omega))
  rw [Rat.cast_sum, Rat.cast_zero] at hq
  rw [partialFracKernel_def, Complex.exp_zero, ← hq]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one,
    show ((2 : ℚ) : ℂ) = 1 + 1 by norm_num, one_div, div_eq_mul_inv, inv_pow]

/-- Oddness $G(-z) = -G(z)$ of `partialFracKernel` for every odd $m \ge 3$. -/
theorem partialFracKernel_neg {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) (z : ℂ) :
    partialFracKernel m (-z) = -partialFracKernel m z := by
  by_cases hz : Complex.exp z + 1 = 0
  · have h0 : ∀ w : ℂ, Complex.exp w + 1 = 0 → partialFracKernel m w = 0 := fun w hw ↦ by
      rw [partialFracKernel_def]
      exact Finset.sum_eq_zero fun l hl ↦ by
        rw [hw, zero_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hl).1), div_zero]
    rw [h0 (-z) (exp_neg_add_one_eq_zero_iff.mpr hz), h0 z hz, neg_zero]
  · obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n + 1 := ⟨m / 2, by omega⟩
    let x : ℂ := (Complex.exp z + 1)⁻¹
    have h1mx : (Complex.exp (-z) + 1)⁻¹ = 1 - x := by
      have hexp0 : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
      have hsub : 1 - (Complex.exp z + 1)⁻¹ = Complex.exp z / (Complex.exp z + 1) := by
        field_simp [hz]; ring
      have heq : Complex.exp (-z) + 1 = (Complex.exp z + 1) / Complex.exp z := by
        rw [Complex.exp_neg]; field_simp [hexp0]; ring
      dsimp only [x]; rw [heq, inv_div, hsub]
    have hev_add : Polynomial.aeval x ((logisticPoly (2 * n + 1)).comp
        ((1 : Polynomial ℚ) - Polynomial.X) + logisticPoly (2 * n + 1)) = 0 := by
      rw [logisticPoly_comp_one_sub_add_self (2 * n + 1) hm hodd, map_zero]
    rw [map_add, Polynomial.aeval_comp, show Polynomial.aeval x
      ((1 : Polynomial ℚ) - Polynomial.X) = 1 - x by simp] at hev_add
    have hev_w : ∀ y : ℂ, ∑ l ∈ Finset.Icc 1 (2 * n + 1), (wStd (2 * n + 1) l : ℂ) * y ^ l =
        (-1 : ℂ) ^ (n + 1) * Polynomial.aeval y (logisticPoly (2 * n + 1)) := fun y ↦ by
      simpa only [map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_C,
        Polynomial.aeval_X, eq_ratCast] using
        congrArg (Polynomial.aeval y) (sum_wStd_mul_X_pow_odd n)
    have hleft : partialFracKernel (2 * n + 1) (-z) =
        ∑ l ∈ Finset.Icc 1 (2 * n + 1), (wStd (2 * n + 1) l : ℂ) * (1 - x) ^ l := by
      rw [partialFracKernel_def]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [div_eq_mul_inv, ← inv_pow, h1mx]
    have hright : partialFracKernel (2 * n + 1) z =
        ∑ l ∈ Finset.Icc 1 (2 * n + 1), (wStd (2 * n + 1) l : ℂ) * x ^ l := by
      rw [partialFracKernel_def]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [div_eq_mul_inv, ← inv_pow]
    exact eq_neg_of_add_eq_zero_left <| by
      rw [hleft, hright, hev_w (1 - x), hev_w x, ← mul_add, hev_add, mul_zero]

/-- Evenness of `realPartialFracIntegrand` on $\mathbb{R}$ for odd $m \ge 3$. -/
theorem realPartialFracIntegrand_even {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) (u : ℝ) :
    realPartialFracIntegrand m (-u) = realPartialFracIntegrand m u := by
  apply Complex.ofReal_inj.mp
  rw [← partialFracKernel_div_real, ← partialFracKernel_div_real, Complex.ofReal_neg,
    partialFracKernel_neg hm hodd (u : ℂ), neg_div_neg_eq]

/-- Equality of `realPartialFracIntegrand` and `symmIntegrand` for odd $m \ge 3$. -/
theorem realPartialFracIntegrand_eq_symmIntegrand {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1)
    (u : ℝ) :
    realPartialFracIntegrand m u = symmIntegrand m u := by
  rw [realPartialFracIntegrand_def, symmIntegrand_def]
  have hdiff_c :
      ((∑ l ∈ Finset.Icc 1 m, (wStd m l : ℝ) / (Real.exp u + 1) ^ l -
          ∑ l ∈ Finset.Icc 1 m, (wStd m l : ℝ) / (Real.exp (-u) + 1) ^ l : ℝ) : ℂ) =
        ((2 * ∑ l ∈ Finset.Icc 1 m, (wStd m l : ℝ) / (Real.exp u + 1) ^ l : ℝ) : ℂ) := by
    have hc : partialFracKernel m (u : ℂ) - partialFracKernel m (-(u : ℂ)) =
        2 * partialFracKernel m (u : ℂ) := by rw [partialFracKernel_neg hm hodd (u : ℂ)]; ring
    simpa only [partialFracKernel_def, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_div,
      Complex.ofReal_ratCast, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat] using hc
  have hterm : ∀ l : ℕ,
      (wStd m l : ℝ) / (Real.exp u + 1) ^ l - (wStd m l : ℝ) / (Real.exp (-u) + 1) ^ l =
        ∑ p ∈ Finset.range l,
          (wStd m l : ℝ) * (1 - Real.exp u) * Real.exp (u * (p : ℝ)) /
            (Real.exp u + 1) ^ l := fun l ↦ by
    have hexp_neg : Real.exp (-u) + 1 = (Real.exp u)⁻¹ * (Real.exp u + 1) := by
      rw [Real.exp_neg, mul_add, mul_one, inv_mul_cancel₀ (Real.exp_ne_zero u), add_comm]
    have hpow_neg : (wStd m l : ℝ) / (Real.exp (-u) + 1) ^ l =
        (wStd m l : ℝ) * Real.exp u ^ l / (Real.exp u + 1) ^ l := by
      rw [hexp_neg, mul_pow, div_eq_mul_inv, mul_inv, inv_pow, inv_inv, div_eq_mul_inv]; ring
    have hsum_eq : ∑ p ∈ Finset.range l, Real.exp (u * (p : ℝ)) =
        ∑ p ∈ Finset.range l, Real.exp u ^ p :=
      Finset.sum_congr rfl fun p _ ↦ by rw [mul_comm u (p : ℝ), Real.exp_nat_mul]
    have hgeom : (1 - Real.exp u) * ∑ p ∈ Finset.range l, Real.exp (u * (p : ℝ)) =
        1 - Real.exp u ^ l := by
      rw [hsum_eq]; linear_combination -(geom_sum_mul (Real.exp u) l)
    rw [hpow_neg, ← sub_div, ← mul_one_sub (wStd m l : ℝ), ← hgeom, Finset.mul_sum,
      Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hsum_symm :
      2 * ∑ l ∈ Finset.Icc 1 m, (wStd m l : ℝ) / (Real.exp u + 1) ^ l =
        ∑ l ∈ Finset.Icc 1 m, ∑ p ∈ Finset.range l,
          (wStd m l : ℝ) * (1 - Real.exp u) * Real.exp (u * (p : ℝ)) / (Real.exp u + 1) ^ l := by
    rw [← Complex.ofReal_inj.mp hdiff_c, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ hterm l
  rw [← hsum_symm]
  by_cases hu : u = 0
  · subst hu; simp
  · rw [div_mul_eq_div_div, mul_div_cancel_left₀ _ two_ne_zero]

/-- Rewriting `2 * symmIntegrand m u` with `u` distributed inside the double sum. -/
theorem two_mul_symmIntegrand_eq (m : ℕ) (u : ℝ) :
    2 * symmIntegrand m u =
      ∑ l ∈ Finset.Icc 1 m, ∑ p ∈ Finset.range l,
        (wStd m l : ℝ) * (1 - Real.exp u) * Real.exp (u * (p : ℝ)) /
          (u * (Real.exp u + 1) ^ l) := by
  rw [symmIntegrand_def]
  by_cases hu : u = 0
  · subst hu; simp
  · rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [div_div, mul_comm ((Real.exp u + 1) ^ l) u]

end KernelAndParity

/-! ### 2. Regularity near zero, exponential decay, and integrability -/

section RegularityAndIntegrability

/-- Nonvanishing of $e^z + 1$ on the closed unit disk `Metric.closedBall 0 1`. -/
theorem exp_add_one_ne_zero_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Complex.exp z + 1 ≠ 0 := by
  intro hexp
  obtain ⟨k, rfl⟩ := exp_add_one_eq_zero_iff.mp hexp
  have hk_abs : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
    rcases le_or_gt 0 k with hk | hk
    · exact (by exact_mod_cast (by omega : 1 ≤ 2 * k + 1) : (1 : ℝ) ≤ 2 * k + 1).trans
        (le_abs_self _)
    · exact (by exact_mod_cast (by omega : 1 ≤ -(2 * k + 1)) : (1 : ℝ) ≤ -(2 * k + 1)).trans
        (neg_le_abs _)
  have hnorm : (2 : ℝ) ≤ ‖(((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, abs_mul,
      abs_of_pos Real.pi_pos]
    nlinarith [Real.two_le_pi]
  linarith

private lemma exp_ofReal_add_one_ne_zero (x : ℝ) : Complex.exp (x : ℂ) + 1 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  rw [Complex.add_re, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.one_re,
    Complex.zero_re] at hre
  linarith [Real.exp_pos x]

/-- Complex differentiability of `partialFracKernel m` away from the zeros of $e^z + 1$. -/
theorem differentiableAt_partialFracKernel {m : ℕ} {z : ℂ} (hz : Complex.exp z + 1 ≠ 0) :
    DifferentiableAt ℂ (partialFracKernel m) z := by
  change DifferentiableAt ℂ
    (fun w ↦ ∑ l ∈ Finset.Icc 1 m, (wStd m l : ℂ) / (Complex.exp w + 1) ^ l) z
  exact DifferentiableAt.fun_sum fun l _ ↦ by
    have hpow : (Complex.exp z + 1) ^ l ≠ 0 := pow_ne_zero l hz
    fun_prop (disch := exact hpow)

/-- Continuity of `dslope (partialFracKernel m) 0` on the closed unit disk. -/
theorem continuousOn_dslope_partialFracKernel (m : ℕ) :
    ContinuousOn (dslope (partialFracKernel m) 0) (Metric.closedBall 0 1) := by
  rw [continuousOn_dslope (Metric.closedBall_mem_nhds 0 zero_lt_one)]
  refine ⟨fun z hz ↦ ?_, differentiableAt_partialFracKernel
    (exp_add_one_ne_zero_of_norm_le_one (by norm_num))⟩
  have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  exact (differentiableAt_partialFracKernel
    (exp_add_one_ne_zero_of_norm_le_one hz1)).continuousAt.continuousWithinAt

/-- Continuity of $x \mapsto \mathrm{dslope}(G_m, 0)(x)$ on all of $\mathbb{R}$. -/
theorem continuous_dslope_partialFracKernel_ofReal (m : ℕ) :
    Continuous (fun x : ℝ ↦ dslope (partialFracKernel m) 0 (x : ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    simpa only [Function.comp_def, Complex.ofReal_zero] using (continuousAt_dslope_same.mpr
      (differentiableAt_partialFracKernel (exp_ofReal_add_one_ne_zero 0))).comp
      Complex.continuous_ofReal.continuousAt
  · exact ((continuousAt_dslope_of_ne (Complex.ofReal_ne_zero.mpr hx)).mpr
      (differentiableAt_partialFracKernel (exp_ofReal_add_one_ne_zero x)).continuousAt).comp
      Complex.continuous_ofReal.continuousAt

/-- Uniform bound on `‖partialFracKernel m z / z‖` on `0 < ‖z‖ ≤ 1`. -/
theorem exists_bound_partialFracKernel_div_closedBall {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ 1 → ‖partialFracKernel m z / z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (continuousOn_dslope_partialFracKernel m)
  refine ⟨max C 0, le_max_right C 0, fun z hz0 hz1 ↦ ?_⟩
  have hdslope : dslope (partialFracKernel m) 0 z = partialFracKernel m z / z := by
    rw [dslope_of_ne _ (norm_pos_iff.mp hz0), slope_def_module, sub_zero, smul_eq_mul,
      partialFracKernel_zero hm hodd, sub_zero, inv_mul_eq_div]
  have hmem : z ∈ Metric.closedBall (0 : ℂ) 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz1
  rw [← hdslope]; exact (hC z hmem).trans (le_max_left C 0)

private def wStdAbsSum (m : ℕ) : ℝ := ∑ l ∈ Finset.Icc 1 m, |(wStd m l : ℝ)|

private lemma norm_partialFracKernel_le_of_one_le_re {m : ℕ} {z : ℂ} (hz : 1 ≤ z.re) :
    ‖partialFracKernel m z‖ ≤ (2 * wStdAbsSum m) * Real.exp (-z.re) := by
  have hexp_ge : 2 ≤ ‖Complex.exp z‖ := by
    rw [Complex.norm_exp]
    exact (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr hz)
  have hden_ge : ‖Complex.exp z‖ / 2 ≤ ‖Complex.exp z + 1‖ := by
    have htri := norm_sub_le_norm_add (Complex.exp z) (1 : ℂ)
    rw [norm_one] at htri; linarith
  rw [partialFracKernel_def, wStdAbsSum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ l ∈ Finset.Icc 1 m, ‖(wStd m l : ℂ) / (Complex.exp z + 1) ^ l‖
      ≤ ∑ l ∈ Finset.Icc 1 m, 2 * |(wStd m l : ℝ)| * Real.exp (-z.re) := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hpow_ge : ‖Complex.exp z‖ / 2 ≤ ‖Complex.exp z + 1‖ ^ l :=
          (le_self_pow₀ (by linarith) (Nat.ne_of_gt (Finset.mem_Icc.mp hl).1)).trans
            (pow_le_pow_left₀ (by linarith) hden_ge l)
        have hinv : (‖Complex.exp z + 1‖ ^ l)⁻¹ ≤ 2 * Real.exp (-z.re) := by
          rw [Real.exp_neg, ← Complex.norm_exp]
          exact (inv_anti₀ (by linarith) hpow_ge).trans_eq (by ring)
        rw [norm_div, norm_pow, Complex.norm_ratCast, div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_left hinv (abs_nonneg _)).trans_eq (by ring)
    _ = (2 * ∑ l ∈ Finset.Icc 1 m, |(wStd m l : ℝ)|) * Real.exp (-z.re) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Exponential decay of `‖partialFracKernel m z‖` when `1 ≤ |z.re|`. -/
theorem norm_partialFracKernel_le_of_one_le_abs_re {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1)
    {z : ℂ} (hz : 1 ≤ |z.re|) :
    ‖partialFracKernel m z‖ ≤
      (2 * ∑ l ∈ Finset.Icc 1 m, |(wStd m l : ℝ)|) * Real.exp (-|z.re|) := by
  change ‖partialFracKernel m z‖ ≤ (2 * wStdAbsSum m) * Real.exp (-|z.re|)
  rcases le_total 0 z.re with hre | hre
  · rw [abs_of_nonneg hre] at hz ⊢; exact norm_partialFracKernel_le_of_one_le_re hz
  · rw [abs_of_nonpos hre] at hz ⊢
    rw [← norm_neg, ← partialFracKernel_neg hm hodd z]
    simpa only [Complex.neg_re] using norm_partialFracKernel_le_of_one_le_re (z := -z) hz

private lemma norm_partialFracKernel_le_of_exp_eq_direct {m : ℕ} {z : ℂ}
    (hexp : Complex.exp z = (Real.exp z.re : ℂ)) :
    ‖partialFracKernel m z‖ ≤ wStdAbsSum m * Real.exp (-z.re) := by
  rw [partialFracKernel_def, wStdAbsSum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ l ∈ Finset.Icc 1 m, ‖(wStd m l : ℂ) / (Complex.exp z + 1) ^ l‖
      ≤ ∑ l ∈ Finset.Icc 1 m, |(wStd m l : ℝ)| * Real.exp (-z.re) := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hden : ‖Complex.exp z + 1‖ = Real.exp z.re + 1 := by
          rw [hexp, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hpow_ge : Real.exp z.re ≤ ‖Complex.exp z + 1‖ ^ l := by
          rw [hden]
          exact (by linarith : Real.exp z.re ≤ Real.exp z.re + 1).trans
            (le_self_pow₀ (by linarith [Real.exp_pos z.re])
              (Nat.ne_of_gt (Finset.mem_Icc.mp hl).1))
        rw [norm_div, norm_pow, Complex.norm_ratCast, div_eq_mul_inv, Real.exp_neg]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos z.re) hpow_ge) (abs_nonneg _)
    _ = (∑ l ∈ Finset.Icc 1 m, |(wStd m l : ℝ)|) * Real.exp (-z.re) := (Finset.sum_mul ..).symm

/-- Exponential decay along lines where $e^z = e^{\mathrm{Re}\,z}$ (real axis and top edges). -/
theorem norm_partialFracKernel_le_of_exp_eq {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1)
    {z : ℂ} (hexp : Complex.exp z = (Real.exp z.re : ℂ)) :
    ‖partialFracKernel m z‖ ≤ (∑ l ∈ Finset.Icc 1 m, |(wStd m l : ℝ)|) * Real.exp (-|z.re|) := by
  change ‖partialFracKernel m z‖ ≤ wStdAbsSum m * Real.exp (-|z.re|)
  rcases le_total 0 z.re with hre | hre
  · rw [abs_of_nonneg hre]; exact norm_partialFracKernel_le_of_exp_eq_direct hexp
  · rw [abs_of_nonpos hre, ← norm_neg, ← partialFracKernel_neg hm hodd z]
    have hexp_neg : Complex.exp (-z) = (Real.exp (-z).re : ℂ) := by
      rw [Complex.exp_neg, hexp, Complex.neg_re, Real.exp_neg, Complex.ofReal_inv]
    simpa only [Complex.neg_re] using norm_partialFracKernel_le_of_exp_eq_direct hexp_neg

private lemma dslope_ofReal_re_eq {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) {u : ℝ}
    (hu : u ≠ 0) :
    (dslope (partialFracKernel m) 0 (u : ℂ)).re = realPartialFracIntegrand m u := by
  rw [dslope_of_ne _ (Complex.ofReal_ne_zero.mpr hu), slope_def_module, sub_zero, smul_eq_mul,
    partialFracKernel_zero hm hodd, sub_zero, inv_mul_eq_div, partialFracKernel_div_real,
    Complex.ofReal_re]

/-- Integrability of `realPartialFracIntegrand m` on `(0, ∞)` for odd $m \ge 3$. -/
theorem integrableOn_Ioi_realPartialFracIntegrand {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    IntegrableOn (realPartialFracIntegrand m) (Set.Ioi (0 : ℝ)) := by
  let g : ℝ → ℝ := fun u ↦ (dslope (partialFracKernel m) 0 (u : ℂ)).re
  have hg_cont : Continuous g :=
    Complex.continuous_re.comp (continuous_dslope_partialFracKernel_ofReal m)
  have hmeas : AEStronglyMeasurable (realPartialFracIntegrand m) volume :=
    hg_cont.aestronglyMeasurable.congr (by
      filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (0 : ℝ))] with u hu
      exact dslope_ofReal_re_eq hm hodd hu)
  have hIoc : IntegrableOn (realPartialFracIntegrand m) (Set.Ioc (0 : ℝ) 1) :=
    ((hg_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun _ hu ↦ dslope_ofReal_re_eq hm hodd hu.1.ne') measurableSet_Ioc
  have hIoi1 : IntegrableOn (realPartialFracIntegrand m) (Set.Ioi (1 : ℝ)) := by
    refine ((integrableOn_exp_neg_Ioi 1).const_mul (wStdAbsSum m)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hnorm : ‖realPartialFracIntegrand m u‖ = ‖partialFracKernel m (u : ℂ)‖ / u := by
      rw [← Complex.norm_real, ← partialFracKernel_div_real, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hu0]
    have hle := norm_partialFracKernel_le_of_exp_eq hm hodd (z := (u : ℂ))
      (by simp [Complex.ofReal_exp])
    change ‖partialFracKernel m (u : ℂ)‖ ≤ wStdAbsSum m * Real.exp (-|(u : ℂ).re|) at hle
    simp only [Complex.ofReal_re, abs_of_pos hu0] at hle
    rw [hnorm]; exact (div_le_self (norm_nonneg _) hu.le).trans hle
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi1

/-- Global integrability of `realPartialFracIntegrand m` on $\mathbb{R}$ for odd $m \ge 3$. -/
theorem integrable_realPartialFracIntegrand {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    Integrable (realPartialFracIntegrand m) := by
  have hIoi := integrableOn_Ioi_realPartialFracIntegrand hm hodd
  have hIio : IntegrableOn (realPartialFracIntegrand m) (Set.Iio (0 : ℝ)) := by
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext u; simp
    have hcomp := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2 hIoi
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun u _ ↦ realPartialFracIntegrand_even hm hodd u) measurableSet_Iio
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ))]
  exact hIio.union ((integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp hIoi)

/-- Integrability of `symmIntegrand m` on `(0, ∞)` for odd $m \ge 3$. -/
theorem integrableOn_Ioi_symmIntegrand {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    IntegrableOn (symmIntegrand m) (Set.Ioi (0 : ℝ)) :=
  (integrableOn_Ioi_realPartialFracIntegrand hm hodd).congr_fun
    (fun u _ ↦ realPartialFracIntegrand_eq_symmIntegrand hm hodd u) measurableSet_Ioi

/-- Integrability of the half-line grouped double sum integrand on `(0, ∞)` for odd $m \ge 3$. -/
theorem integrableOn_Ioi_eq23_integrand {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    IntegrableOn
      (fun u : ℝ ↦ ∑ l ∈ Finset.Icc 1 m, ∑ p ∈ Finset.range l,
        (wStd m l : ℝ) * (1 - Real.exp u) * Real.exp (u * (p : ℝ)) / (u * (Real.exp u + 1) ^ l))
      (Set.Ioi (0 : ℝ)) :=
  MeasureTheory.IntegrableOn.congr_fun ((integrableOn_Ioi_symmIntegrand hm hodd).const_mul 2)
    (fun u _ ↦ two_mul_symmIntegrand_eq m u) measurableSet_Ioi

/-- Evenness reduction of the whole-line integral of `realPartialFracIntegrand` to `(0, ∞)`. -/
theorem integral_realPartialFracIntegrand_eq_two_mul_Ioi {m : ℕ} (hm : 3 ≤ m)
    (hodd : m % 2 = 1) :
    (∫ u : ℝ, realPartialFracIntegrand m u) =
      2 * ∫ u in Set.Ioi (0 : ℝ), realPartialFracIntegrand m u := by
  have hint := integrable_realPartialFracIntegrand hm hodd
  have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext u; simp
  have hIio_eq :
      ∫ u in Set.Iio (0 : ℝ), realPartialFracIntegrand m u =
        ∫ u in Set.Ioi (0 : ℝ), realPartialFracIntegrand m u := by
    have hmp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (realPartialFracIntegrand m) (Set.Ioi 0)
    rw [hpre] at hmp
    exact (setIntegral_congr_fun measurableSet_Iio fun u _ ↦
      (realPartialFracIntegrand_even hm hodd u).symm).trans hmp
  rw [← setIntegral_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)),
    setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici
      hint.integrableOn hint.integrableOn,
    hIio_eq, integral_Ici_eq_integral_Ioi, two_mul]

end RegularityAndIntegrability

/-! ### 3. Outer-edge limits and general odd-zeta integral formulas -/

section ContourLimitsAndMainTheorems

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hfs : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
      rw [show (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i from funext fun _ ↦ by simp]
      exact IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hfs,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuousOn_partialFracKernel_div_contour {m n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hεpi : ε < Real.pi) :
    ContinuousOn (fun z : ℂ ↦ partialFracKernel m z / z)
      (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε '' Set.Icc 0 4) := by
  have hcongr :
      Set.EqOn (fun z : ℂ ↦ partialFracKernel m z / z)
        (fun z : ℂ ↦ ∑ l ∈ Finset.Icc 1 m, (wStd m l : ℂ) / (z * (Complex.exp z + 1) ^ l))
        (indentedRectBoundary (2 * (n : ℝ) * Real.pi) ε '' Set.Icc 0 4) := fun z _ ↦ by
    dsimp only; rw [partialFracKernel_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [div_div, mul_comm ((Complex.exp z + 1) ^ l) z]
  refine ContinuousOn.congr (continuousOn_finsetSum _ fun l _ ↦ ?_) hcongr
  exact ((continuousOn_inv_mul_exp_add_one_pow hn hε hεpi l).const_mul (wStd m l : ℂ)).congr
    fun _ _ ↦ (mul_one_div _ _).symm

private def outerEdges (m : ℕ) (R : ℝ) : ℂ :=
  Complex.I • (∫ y in (0 : ℝ)..R,
      partialFracKernel m ((R : ℂ) + (y : ℂ) * Complex.I) / ((R : ℂ) + (y : ℂ) * Complex.I)) -
    (∫ x in (-R)..R,
      partialFracKernel m ((x : ℂ) + (R : ℂ) * Complex.I) / ((x : ℂ) + (R : ℂ) * Complex.I)) -
    Complex.I • (∫ y in (0 : ℝ)..R,
      partialFracKernel m (-(R : ℂ) + (y : ℂ) * Complex.I) /
        (-(R : ℂ) + (y : ℂ) * Complex.I))

private lemma fixed_n_contour_limit_eps_zero {m n : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1)
    (hn : 1 ≤ n) :
    ((∫ x in (-(2 * (n : ℝ) * Real.pi))..(2 * (n : ℝ) * Real.pi),
        realPartialFracIntegrand m x : ℝ) : ℂ) + outerEdges m (2 * (n : ℝ) * Real.pi) =
      2 * (Real.Gamma (m : ℝ) : ℂ) / (Real.pi : ℂ) ^ (m - 1) *
        (Harmonic.oddHarmonic n (m : ℝ) : ℂ) := by
  set R : ℝ := 2 * (n : ℝ) * Real.pi
  have hleft_const : ∀ {ε : ℝ}, 0 < ε → ε < Real.pi →
      (∫ x in (-R)..(-ε), partialFracKernel m (x : ℂ) / (x : ℂ)) +
        (∫ θ in Real.pi..0,
          ((ε : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) •
            (partialFracKernel m ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
              ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) +
        (∫ x in ε..R, partialFracKernel m (x : ℂ) / (x : ℂ)) + outerEdges m R =
        2 * (Real.Gamma (m : ℝ) : ℂ) / (Real.pi : ℂ) ^ (m - 1) *
          (Harmonic.oddHarmonic n (m : ℝ) : ℂ) := by
    intro ε hε hεpi
    let γ := indentedRectBoundary R ε
    have hsplit :
        ∫ t in (0 : ℝ)..4, deriv γ t • (partialFracKernel m (γ t) / γ t) =
          (∫ x in (-R)..(-ε), partialFracKernel m (x : ℂ) / (x : ℂ)) +
            (∫ θ in Real.pi..0,
              ((ε : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) •
                (partialFracKernel m ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
                  ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) +
            (∫ x in ε..R, partialFracKernel m (x : ℂ) / (x : ℂ)) + outerEdges m R := by
      rw [integral_indentedRectBoundary (f := fun z ↦ partialFracKernel m z / z)
        (continuousOn_partialFracKernel_div_contour hn hε hεpi)]
      dsimp only [outerEdges]; rw [add_sub_assoc, add_sub_assoc]
    have hcongr :
        ∫ t in (0 : ℝ)..4, deriv γ t • (partialFracKernel m (γ t) / γ t) =
          ∑ l ∈ Finset.Icc 1 m, ∫ t in (0 : ℝ)..4,
            deriv γ t • ((wStd m l : ℂ) / (γ t * (Complex.exp (γ t) + 1) ^ l)) := by
      have hfn : (fun t : ℝ ↦ deriv γ t • (partialFracKernel m (γ t) / γ t)) =
          fun t : ℝ ↦ ∑ l ∈ Finset.Icc 1 m,
            deriv γ t • ((wStd m l : ℂ) / (γ t * (Complex.exp (γ t) + 1) ^ l)) := by
        ext t; rw [partialFracKernel_def, Finset.sum_div, Finset.smul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by
          rw [div_div, mul_comm ((Complex.exp (γ t) + 1) ^ l)]
      rw [hfn]
      refine intervalIntegral_finset_sum (Finset.Icc 1 m) fun l _ ↦ ?_
      have hγ := isPiecewiseC1On_indentedRectBoundary R ε
      have hc : ContinuousOn (fun z : ℂ ↦ (wStd m l : ℂ) / (z * (Complex.exp z + 1) ^ l))
          (γ '' Set.Icc 0 4) :=
        ((continuousOn_inv_mul_exp_add_one_pow hn hε hεpi l).const_mul (wStd m l : ℂ)).congr
          fun _ _ ↦ (mul_one_div _ _).symm
      exact hγ.intervalIntegrable_deriv.smul_continuousOn
        (hc.comp hγ.continuousOn
          (by rw [Set.uIcc_of_le (by norm_num)]; exact Set.mapsTo_image _ _))
    have hcor := corollary_3_1_oddHarmonic (m := m) (n := n) (by omega) hn hε hεpi
    simp only [hodd, ↓reduceIte, pow_zero, mul_one] at hcor
    rw [← hsplit, hcongr, hcor]
  have hreal_c : Integrable (fun x : ℝ ↦ (realPartialFracIntegrand m x : ℂ)) volume :=
    (integrable_realPartialFracIntegrand hm hodd).ofReal
  have hlim_left :
      Tendsto (fun ε : ℝ ↦ ∫ x in (-R)..(-ε), partialFracKernel m (x : ℂ) / (x : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∫ x in (-R)..0, (realPartialFracIntegrand m x : ℂ))) := by
    have htend :
        Tendsto (fun ε : ℝ ↦ ∫ x in (-R)..(-ε), (realPartialFracIntegrand m x : ℂ))
          (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (∫ x in (-R)..0, (realPartialFracIntegrand m x : ℂ))) := by
      have hcont :
          Continuous (fun ε : ℝ ↦ ∫ x in (-R)..(-ε), (realPartialFracIntegrand m x : ℂ)) :=
        (hreal_c.continuous_primitive (-R)).comp continuous_neg
      simpa only [neg_zero] using
        ((hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
    exact htend.congr' (Eventually.of_forall fun _ ↦
      intervalIntegral.integral_congr fun x _ ↦ (partialFracKernel_div_real m x).symm)
  have hlim_right :
      Tendsto (fun ε : ℝ ↦ ∫ x in ε..R, partialFracKernel m (x : ℂ) / (x : ℂ))
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (∫ x in (0 : ℝ)..R, (realPartialFracIntegrand m x : ℂ))) := by
    have hcont : Continuous (fun a : ℝ ↦ -(∫ x in R..a, (realPartialFracIntegrand m x : ℂ))) :=
      (hreal_c.continuous_primitive R).neg
    have hcont' : Continuous (fun a : ℝ ↦ ∫ x in a..R, (realPartialFracIntegrand m x : ℂ)) := by
      simpa only [← intervalIntegral.integral_symm R] using hcont
    exact (hcont'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Eventually.of_forall fun _ ↦
        intervalIntegral.integral_congr fun x _ ↦ (partialFracKernel_div_real m x).symm)
  obtain ⟨C₀, _, hC₀⟩ := exists_bound_partialFracKernel_div_closedBall hm hodd
  have hlim_semi := tendsto_semicircle_integral_zero (f := fun z ↦ partialFracKernel m z / z)
    zero_lt_one hC₀
  have hlim_total := ((hlim_left.add hlim_semi).add hlim_right).add
    (tendsto_const_nhds (x := outerEdges m R))
  have hconst_tend :
      Tendsto (fun ε : ℝ ↦
          (∫ x in (-R)..(-ε), partialFracKernel m (x : ℂ) / (x : ℂ)) +
            (∫ θ in Real.pi..0,
              ((ε : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) •
                (partialFracKernel m ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
                  ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) +
            (∫ x in ε..R, partialFracKernel m (x : ℂ) / (x : ℂ)) + outerEdges m R)
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (2 * (Real.Gamma (m : ℝ) : ℂ) / (Real.pi : ℂ) ^ (m - 1) *
          (Harmonic.oddHarmonic n (m : ℝ) : ℂ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    exact (hleft_const hε.1 hε.2).symm
  have heq := tendsto_nhds_unique hlim_total hconst_tend
  have hsplit_int :
      (∫ x in (-R)..0, (realPartialFracIntegrand m x : ℂ)) +
          ∫ x in (0 : ℝ)..R, (realPartialFracIntegrand m x : ℂ) =
        ((∫ x in (-R)..R, realPartialFracIntegrand m x : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hreal_c.intervalIntegrable
        hreal_c.intervalIntegrable, intervalIntegral.integral_ofReal]
  rw [add_zero, hsplit_int] at heq
  exact heq

private lemma exp_add_two_mul_nat_pi_I (x : ℝ) (n : ℕ) :
    Complex.exp ((x : ℂ) + ((2 * (n : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) =
      (Real.exp x : ℂ) := by
  rw [show (x : ℂ) + ((2 * (n : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I =
      (x : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one, Complex.ofReal_exp]

private lemma tendsto_outerEdges_zero {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    Tendsto (fun n : ℕ ↦ outerEdges m (2 * (n : ℝ) * Real.pi)) atTop (𝓝 0) := by
  have hR_tend : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * Real.pi) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_mul_const Real.pi_pos
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖outerEdges m (2 * (n : ℝ) * Real.pi)‖ ≤
        4 * wStdAbsSum m * Real.exp (-(2 * (n : ℝ) * Real.pi)) +
          2 * wStdAbsSum m / (2 * (n : ℝ) * Real.pi) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    set R : ℝ := 2 * (n : ℝ) * Real.pi
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hR1 : 1 ≤ R := by nlinarith [Real.two_le_pi]
    have hR0 : 0 < R := by positivity
    have hright : ∀ y ∈ Set.Icc (0 : ℝ) R,
        ‖partialFracKernel m ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (2 * wStdAbsSum m) * Real.exp (-R) := fun y _ ↦ by
      simpa only [wStdAbsSum, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        abs_of_pos hR0] using norm_partialFracKernel_le_of_one_le_abs_re hm hodd
          (z := (R : ℂ) + (y : ℂ) * Complex.I) (by simp [abs_of_pos hR0, hR1])
    have hleft : ∀ y ∈ Set.Icc (0 : ℝ) R,
        ‖partialFracKernel m (-(R : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (2 * wStdAbsSum m) * Real.exp (-R) := fun y _ ↦ by
      simpa only [wStdAbsSum, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        abs_neg, abs_of_pos hR0] using norm_partialFracKernel_le_of_one_le_abs_re hm hodd
          (z := -(R : ℂ) + (y : ℂ) * Complex.I) (by simp [abs_of_pos hR0, hR1])
    have htop : ∀ x ∈ Set.Icc (-R) R,
        ‖partialFracKernel m ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤
          wStdAbsSum m * Real.exp (-|x|) := fun x _ ↦ by
      simpa only [wStdAbsSum, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] using
        norm_partialFracKernel_le_of_exp_eq hm hodd (z := (x : ℂ) + (R : ℂ) * Complex.I) (by
          simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] using
            exp_add_two_mul_nat_pi_I x n)
    have hout := outerEdgesIntegral_norm_le hR0 hright hleft htop
    change ‖outerEdges m R‖ ≤ 2 * (2 * wStdAbsSum m * Real.exp (-R)) + 2 * wStdAbsSum m / R
      at hout
    linarith
  have hlim1 : Tendsto (fun n : ℕ ↦ 4 * wStdAbsSum m * Real.exp (-(2 * (n : ℝ) * Real.pi)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hR_tend).const_mul (4 * wStdAbsSum m)
  refine squeeze_zero_norm' hbound ?_
  simpa only [add_zero] using hlim1.add (tendsto_const_nhds (x := 2 * wStdAbsSum m) |>.div_atTop
    hR_tend)

/-- Whole-line grouped partial-fraction integral representation for $\mathrm{Re}\,\zeta(m)$ at
every odd integer $m \ge 3$. -/
theorem odd_zeta_integral_eq_real {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    2 * ((m - 1).factorial : ℝ) * (1 - 1 / (2 : ℝ) ^ m) *
        ((riemannZeta (m : ℂ)).re / Real.pi ^ (m - 1)) =
      ∫ u : ℝ, ∑ l ∈ Finset.Icc 1 m, (wStd m l : ℝ) / (u * (Real.exp u + 1) ^ l) := by
  have hR_top : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * Real.pi) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_mul_const Real.pi_pos
  have hlim_int :
      Tendsto (fun n : ℕ ↦
          ((∫ x in (-(2 * (n : ℝ) * Real.pi))..(2 * (n : ℝ) * Real.pi),
              realPartialFracIntegrand m x : ℝ) : ℂ))
        atTop (𝓝 ((∫ u : ℝ, realPartialFracIntegrand m u : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (intervalIntegral_tendsto_integral
      (integrable_realPartialFracIntegrand hm hodd) (tendsto_neg_atTop_atBot.comp hR_top) hR_top)
  have hlim_lhs :
      Tendsto (fun n : ℕ ↦
          ((∫ x in (-(2 * (n : ℝ) * Real.pi))..(2 * (n : ℝ) * Real.pi),
              realPartialFracIntegrand m x : ℝ) : ℂ) + outerEdges m (2 * (n : ℝ) * Real.pi))
        atTop (𝓝 ((∫ u : ℝ, realPartialFracIntegrand m u : ℝ) : ℂ)) := by
    simpa only [add_zero] using hlim_int.add (tendsto_outerEdges_zero hm hodd)
  have hlim_rhs :
      Tendsto (fun n : ℕ ↦ 2 * (Real.Gamma (m : ℝ) : ℂ) / (Real.pi : ℂ) ^ (m - 1) *
          (Harmonic.oddHarmonic n (m : ℝ) : ℂ)) atTop
        (𝓝 (2 * (Real.Gamma (m : ℝ) : ℂ) / (Real.pi : ℂ) ^ (m - 1) *
          (((1 - 1 / (2 : ℝ) ^ m) * (riemannZeta (m : ℂ)).re : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Harmonic.tendsto_oddHarmonic_natCast_atTop (by omega))).const_mul _
  have hlim_lhs_eq :
      Tendsto (fun n : ℕ ↦ 2 * (Real.Gamma (m : ℝ) : ℂ) / (Real.pi : ℂ) ^ (m - 1) *
          (Harmonic.oddHarmonic n (m : ℝ) : ℂ)) atTop
        (𝓝 ((∫ u : ℝ, realPartialFracIntegrand m u : ℝ) : ℂ)) := by
    refine hlim_lhs.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact fixed_n_contour_limit_eps_zero hm hodd hn
  have heq_r := congrArg Complex.re (tendsto_nhds_unique hlim_rhs hlim_lhs_eq)
  have hGamma : Real.Gamma (m : ℝ) = ((m - 1).factorial : ℝ) := by
    rw [show (m : ℝ) = (((m - 1 : ℕ) : ℝ) + 1) by exact_mod_cast (by omega : m = (m - 1) + 1),
      Real.Gamma_nat_eq_factorial (m - 1)]
  have hre_lhs :
      (2 * (Real.Gamma (m : ℝ) : ℂ) / (Real.pi : ℂ) ^ (m - 1) *
          (((1 - 1 / (2 : ℝ) ^ m) * (riemannZeta (m : ℂ)).re : ℝ) : ℂ)).re =
        2 * ((m - 1).factorial : ℝ) * (1 - 1 / (2 : ℝ) ^ m) *
          ((riemannZeta (m : ℂ)).re / Real.pi ^ (m - 1)) := by
    have hrhs_cast :
        2 * (Real.Gamma (m : ℝ) : ℂ) / (Real.pi : ℂ) ^ (m - 1) *
            (((1 - 1 / (2 : ℝ) ^ m) * (riemannZeta (m : ℂ)).re : ℝ) : ℂ) =
          ((2 * Real.Gamma (m : ℝ) * (1 - 1 / (2 : ℝ) ^ m) *
              ((riemannZeta (m : ℂ)).re / Real.pi ^ (m - 1)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hrhs_cast, Complex.ofReal_re, hGamma]
  rw [Complex.ofReal_re] at heq_r
  rw [← hre_lhs, heq_r]
  exact integral_congr_ae (Filter.Eventually.of_forall (realPartialFracIntegrand_eq_sum m))

/-- Half-line grouped partial-fraction integral representation for $\mathrm{Re}\,\zeta(m)$ at
every odd integer $m \ge 3$. -/
theorem odd_zeta_eq_integral_Ioi {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    (riemannZeta (m : ℂ)).re =
      (2 * Real.pi) ^ (m - 1) / (((2 : ℝ) ^ m - 1) * ((m - 1).factorial : ℝ)) *
        ∫ u in Set.Ioi (0 : ℝ),
          ∑ l ∈ Finset.Icc 1 m, ∑ p ∈ Finset.range l,
            (wStd m l : ℝ) * (1 - Real.exp u) * Real.exp (u * (p : ℝ)) /
              (u * (Real.exp u + 1) ^ l) := by
  have heq := odd_zeta_integral_eq_real hm hodd
  have hreal_eq :
      (∫ u : ℝ, ∑ l ∈ Finset.Icc 1 m, (wStd m l : ℝ) / (u * (Real.exp u + 1) ^ l)) =
        ∫ u : ℝ, realPartialFracIntegrand m u :=
    integral_congr_ae
      (Filter.Eventually.of_forall fun u ↦ (realPartialFracIntegrand_eq_sum m u).symm)
  have hIoi :
      (∫ u : ℝ, realPartialFracIntegrand m u) =
        ∫ u in Set.Ioi (0 : ℝ),
          ∑ l ∈ Finset.Icc 1 m, ∑ p ∈ Finset.range l,
            (wStd m l : ℝ) * (1 - Real.exp u) * Real.exp (u * (p : ℝ)) /
              (u * (Real.exp u + 1) ^ l) := by
    rw [integral_realPartialFracIntegrand_eq_two_mul_Ioi hm hodd,
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [realPartialFracIntegrand_eq_symmIntegrand hm hodd, two_mul_symmIntegrand_eq]
  rw [hreal_eq, hIoi] at heq
  have h2m : ((2 : ℝ) ^ m) ≠ 0 := by positivity
  have h2m1 : (2 : ℝ) ^ m - 1 ≠ 0 :=
    (sub_pos.mpr (by exact_mod_cast (Nat.one_lt_two_pow (by omega) : 1 < 2 ^ m))).ne'
  have hfac : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpi : Real.pi ^ (m - 1) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hpow2 : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ]
  have h2m1' : (2 : ℝ) ^ (m - 1) * 2 - 1 ≠ 0 := by rwa [← hpow2]
  rw [← heq, mul_pow, hpow2]
  field_simp [h2m, h2m1, h2m1', hfac, hpi]

end ContourLimitsAndMainTheorems

/-! ### 4. Explicit integral formulas for $\zeta(3)$, $\zeta(5)$, and $\zeta(7)$ -/

section ExplicitZetaEvaluations

/-- Whole-line hyperbolic-exponential integral evaluation in terms of $\mathrm{Re}\,\zeta(3)$. -/
theorem eq_4 :
    ∫ u : ℝ, Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u) =
      7 / (2 * Real.pi ^ 2) * (riemannZeta 3).re := by
  have heq := odd_zeta_integral_eq_real (m := 3) (by decide) (by decide)
  have hintegrand :
      (fun u : ℝ ↦ Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u)) =
        fun u : ℝ ↦ ∑ l ∈ Finset.Icc 1 3, (wStd 3 l : ℝ) / (u * (Real.exp u + 1) ^ l) := by
    ext u
    have hc : ((Real.exp u * (Real.exp u - 1) / (Real.exp u + 1) ^ 3 : ℝ) : ℂ) =
        ((∑ l ∈ Finset.Icc 1 3, (wStd 3 l : ℝ) / (Real.exp u + 1) ^ l : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_ratCast,
        Complex.ofReal_exp] using zeta_three_partial_fraction (u : ℂ)
    rw [← div_div, Complex.ofReal_inj.mp hc, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [div_div, mul_comm ((Real.exp u + 1) ^ l) u]
  rw [hintegrand, ← heq]; norm_num [Nat.factorial]; ring

/-- Integral representation for $\mathrm{Re}\,\zeta(3)$ over $\mathbb{R}$. -/
theorem lemma_2_1 :
    (riemannZeta 3).re =
      (2 * Real.pi ^ 2 / 7) *
        ∫ u : ℝ, Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u) := by
  rw [eq_4]; field_simp [Real.pi_ne_zero]

/-- Repaired grouped partial-fraction integral representation for $\mathrm{Re}\,\zeta(3)$. -/
theorem repaired_eq_5 :
    (riemannZeta 3).re =
      (2 * Real.pi ^ 2 / 7) *
        ∫ u : ℝ, ((1 : ℝ) / (u * (Real.exp u + 1)) +
          (-3 : ℝ) / (u * (Real.exp u + 1) ^ 2) +
          (2 : ℝ) / (u * (Real.exp u + 1) ^ 3)) := by
  have heq := odd_zeta_integral_eq_real (m := 3) (by decide) (by decide)
  obtain ⟨h1, h2, h3⟩ := wStd_three_eq
  have hsum :
      (fun u : ℝ ↦ ∑ l ∈ Finset.Icc 1 3, (wStd 3 l : ℝ) / (u * (Real.exp u + 1) ^ l)) =
        fun u : ℝ ↦ (1 : ℝ) / (u * (Real.exp u + 1)) +
          (-3 : ℝ) / (u * (Real.exp u + 1) ^ 2) + (2 : ℝ) / (u * (Real.exp u + 1) ^ 3) := by
    ext u
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), h1, h2, h3]
    push_cast; simp only [pow_one, add_assoc]
  rw [hsum] at heq; rw [← heq]; norm_num [Nat.factorial]; field_simp [Real.pi_ne_zero]

/-- Repaired grouped partial-fraction integral representation for $\mathrm{Re}\,\zeta(5)$. -/
theorem theorem_4_1_zeta_five :
    (riemannZeta 5).re =
      (2 * Real.pi) ^ 4 / (((2 : ℝ) ^ 5 - 1) * Real.Gamma 5) *
        ∫ u : ℝ, ((-1 : ℝ) / (u * (Real.exp u + 1)) +
          (15 : ℝ) / (u * (Real.exp u + 1) ^ 2) +
          (-50 : ℝ) / (u * (Real.exp u + 1) ^ 3) +
          (60 : ℝ) / (u * (Real.exp u + 1) ^ 4) +
          (-24 : ℝ) / (u * (Real.exp u + 1) ^ 5)) := by
  have heq := odd_zeta_integral_eq_real (m := 5) (by decide) (by decide)
  obtain ⟨h1, h2, h3, h4, h5⟩ := wStd_five_eq
  have hsum :
      (fun u : ℝ ↦ ∑ l ∈ Finset.Icc 1 5, (wStd 5 l : ℝ) / (u * (Real.exp u + 1) ^ l)) =
        fun u : ℝ ↦ (-1 : ℝ) / (u * (Real.exp u + 1)) +
          (15 : ℝ) / (u * (Real.exp u + 1) ^ 2) + (-50 : ℝ) / (u * (Real.exp u + 1) ^ 3) +
          (60 : ℝ) / (u * (Real.exp u + 1) ^ 4) + (-24 : ℝ) / (u * (Real.exp u + 1) ^ 5) := by
    ext u
    rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      h1, h2, h3, h4, h5]
    push_cast; simp only [pow_one, add_assoc]
  rw [hsum] at heq
  rw [← heq, show (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 4]
  norm_num [Nat.factorial]; field_simp [Real.pi_ne_zero]; ring

/-- Repaired grouped partial-fraction integral representation for $\mathrm{Re}\,\zeta(7)$. -/
theorem theorem_4_1_zeta_seven :
    (riemannZeta 7).re =
      (2 * Real.pi) ^ 6 / (((2 : ℝ) ^ 7 - 1) * Real.Gamma 7) *
        ∫ u : ℝ, ((1 : ℝ) / (u * (Real.exp u + 1)) +
          (-63 : ℝ) / (u * (Real.exp u + 1) ^ 2) +
          (602 : ℝ) / (u * (Real.exp u + 1) ^ 3) +
          (-2100 : ℝ) / (u * (Real.exp u + 1) ^ 4) +
          (3360 : ℝ) / (u * (Real.exp u + 1) ^ 5) +
          (-2520 : ℝ) / (u * (Real.exp u + 1) ^ 6) +
          (720 : ℝ) / (u * (Real.exp u + 1) ^ 7)) := by
  have heq := odd_zeta_integral_eq_real (m := 7) (by decide) (by decide)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := wStd_seven_eq
  have hsum :
      (fun u : ℝ ↦ ∑ l ∈ Finset.Icc 1 7, (wStd 7 l : ℝ) / (u * (Real.exp u + 1) ^ l)) =
        fun u : ℝ ↦ (1 : ℝ) / (u * (Real.exp u + 1)) +
          (-63 : ℝ) / (u * (Real.exp u + 1) ^ 2) + (602 : ℝ) / (u * (Real.exp u + 1) ^ 3) +
          (-2100 : ℝ) / (u * (Real.exp u + 1) ^ 4) + (3360 : ℝ) / (u * (Real.exp u + 1) ^ 5) +
          (-2520 : ℝ) / (u * (Real.exp u + 1) ^ 6) + (720 : ℝ) / (u * (Real.exp u + 1) ^ 7) := by
    ext u
    rw [show Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), h1, h2, h3, h4, h5, h6, h7]
    push_cast; simp only [pow_one, add_assoc]
  rw [hsum] at heq
  rw [← heq, show (7 : ℝ) = ((6 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 6]
  norm_num [Nat.factorial]; field_simp [Real.pi_ne_zero]; ring

end ExplicitZetaEvaluations

end Papers.arxiv_2308_12521

end
