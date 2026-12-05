module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Broucke, Athanasios Kouroupis,
   Karl-Mikael Perfekt, "A note on Bohr’s theorem for Beurling integer systems",
   arXiv:2301.11782, https://arxiv.org/abs/2301.11782v1, DOI:
   https://doi.org/10.1007/s00208-023-02756-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11782.LiNodes

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian

/-!
# Probabilistic Exponential-Sum Concentration for Random Beurling Primes

This module formalizes the prime exponential sum, its continuous logarithmic-integral model,
dyadic concentration failure events, Hoeffding concentration bounds, and the first Borel--Cantelli
finiteness theorem from the proof of Theorem 1.3 in Broucke--Kouroupis--Perfekt (`arXiv:2301.11782`,
`D12.tex`, lines 341--346):

* **Exponential sums and bad-concentration events**: we define the prime exponential sum
  `primeExpSum`, the continuous logarithmic-integral model `modLiExpInt`, their difference
  `primeExpSumDiff`, and the dyadic concentration failure events `badExpSumEvent`, together with
  basic evaluation, conjugation, and non-vacuity properties.
* **Hoeffding concentration and Borel--Cantelli summability**: under the Kolmogorov product measure
  `Measure.infinitePi liNodeMeasure`, the coordinates $\omega(n)$ are independent, so the real and
  imaginary parts of $\omega(n)^{-i m}$ are bounded in $[-1, 1]$ and sub-Gaussian. Using
  Hoeffding's inequality (`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` and
  `ProbabilityTheory.HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun`) together with the
  upper bound `modLi_le_three_mul_div_log_of_one_lt`, we prove
  $P(\mathrm{badExpSumEvent}\;k\;m) \le 4\,\mathrm{liNode}(k)^{-4} m^{-4}$
  (`measure_badExpSumEvent_le`), summability over $(k, m) \in \mathbb{N}_{\ge 1}^2$
  (`tsum_measure_badExpSumEvent_lt_top`), and the first Borel--Cantelli conclusion that almost
  surely only finitely many events occur (`ae_finite_badExpSumEvent_infinitePi`).

## Main declarations

- `Papers.arxiv_2301_11782.primeExpSum`, `Papers.arxiv_2301_11782.primeExpSum_def`,
  `Papers.arxiv_2301_11782.primeExpSum_eq_zero_of_forall_gt`,
  `Papers.arxiv_2301_11782.primeExpSum_eq_sum_range`, `Papers.arxiv_2301_11782.primeExpSum_neg`
- `Papers.arxiv_2301_11782.modLiExpInt`, `Papers.arxiv_2301_11782.modLiExpInt_def`,
  `Papers.arxiv_2301_11782.modLiExpInt_liNode_one`, `Papers.arxiv_2301_11782.modLiExpInt_zero`,
  `Papers.arxiv_2301_11782.modLiExpInt_neg`, `Papers.arxiv_2301_11782.norm_modLiExpInt_sub_le`
- `Papers.arxiv_2301_11782.primeExpSumDiff`, `Papers.arxiv_2301_11782.primeExpSumDiff_def`,
  `Papers.arxiv_2301_11782.primeExpSumDiff_neg`,
  `Papers.arxiv_2301_11782.norm_primeExpSumDiff_neg`
- `Papers.arxiv_2301_11782.badExpSumEvent`, `Papers.arxiv_2301_11782.badExpSumEvent_def`,
  `Papers.arxiv_2301_11782.mem_badExpSumEvent_iff`,
  `Papers.arxiv_2301_11782.const_neg_one_mem_badExpSumEvent_one_one`,
  `Papers.arxiv_2301_11782.const_one_notMem_badExpSumEvent_one_one`
- `Papers.arxiv_2301_11782.measure_badExpSumEvent_le`,
  `Papers.arxiv_2301_11782.tsum_measure_badExpSumEvent_lt_top`,
  `Papers.arxiv_2301_11782.ae_finite_badExpSumEvent_infinitePi`

## Source correspondence

- `D12.tex`, proof of `\label{th: Bohr+RH+LH}`, lines 341--346:
  bad-concentration events `Papers.arxiv_2301_11782.badExpSumEvent`, Hoeffding tail bound
  `Papers.arxiv_2301_11782.measure_badExpSumEvent_le`, double-series summability
  `Papers.arxiv_2301_11782.tsum_measure_badExpSumEvent_lt_top`, and Borel--Cantelli finiteness
  `Papers.arxiv_2301_11782.ae_finite_badExpSumEvent_infinitePi`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11782

open PaperLib.Beurling Complex Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Exponential Sums, Continuous Model, and Bad-Concentration Events -/

private lemma cpow_neg_mul_I_eq_exp {u : ℝ} (hu : 0 < u) (t : ℝ) :
    ((u : ℝ) : ℂ) ^ (-(t : ℂ) * I) = Complex.exp ((-(t * Real.log u) : ℝ) * I) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'), ← Complex.ofReal_log hu.le]
  congr 1; push_cast; ring

private lemma cpow_neg_mul_I_re {u : ℝ} (hu : 0 < u) (t : ℝ) :
    (((u : ℝ) : ℂ) ^ (-(t : ℂ) * I)).re = Real.cos (t * Real.log u) := by
  rw [cpow_neg_mul_I_eq_exp hu, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma cpow_neg_mul_I_im {u : ℝ} (hu : 0 < u) (t : ℝ) :
    (((u : ℝ) : ℂ) ^ (-(t : ℂ) * I)).im = -Real.sin (t * Real.log u) := by
  rw [cpow_neg_mul_I_eq_exp hu, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

private lemma norm_cpow_neg_mul_I {u : ℝ} (hu : 0 < u) (t : ℝ) :
    ‖((u : ℝ) : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
  rw [cpow_neg_mul_I_eq_exp hu, Complex.norm_exp_ofReal_mul_I]

private lemma star_cpow_neg_mul_I {u : ℝ} (hu : 0 < u) (t : ℝ) :
    star (((u : ℝ) : ℂ) ^ (-(t : ℂ) * I)) = ((u : ℝ) : ℂ) ^ (-((-t : ℝ) : ℂ) * I) := by
  apply Complex.ext
  · rw [Complex.star_def, Complex.conj_re, cpow_neg_mul_I_re hu,
      cpow_neg_mul_I_re hu, neg_mul, Real.cos_neg]
  · rw [Complex.star_def, Complex.conj_im, cpow_neg_mul_I_im hu,
      cpow_neg_mul_I_im hu, neg_mul, Real.sin_neg]

private lemma continuousOn_cpow_neg_mul_I (t : ℝ) :
    ContinuousOn (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(t : ℂ) * I)) (Set.Ioi 0) :=
  (ContinuousOn.cexp
    ((Complex.continuous_ofReal.comp_continuousOn
      ((Real.continuousOn_log.mono fun _ hu ↦ (Set.mem_Ioi.mp hu).ne').const_mul t).neg).mul
      continuousOn_const)).congr fun _ hu ↦ cpow_neg_mul_I_eq_exp hu t

private lemma continuousOn_cpow_mul_modLiIntegrand (t : ℝ) :
    ContinuousOn (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(t : ℂ) * I) * (modLiIntegrand u : ℂ))
      (Set.Ioi 0) :=
  (continuousOn_cpow_neg_mul_I t).mul
    (Complex.continuous_ofReal.comp_continuousOn continuousOn_modLiIntegrand)

private lemma intervalIntegrable_cpow_mul_modLiIntegrand (t : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(t : ℂ) * I) * (modLiIntegrand u : ℂ))
      volume a b :=
  ((continuousOn_cpow_mul_modLiIntegrand t).mono fun _ hu ↦ by
    rw [Set.mem_uIcc] at hu
    rcases hu with ⟨h, _⟩ | ⟨h, _⟩
    · exact Set.mem_Ioi.mpr (ha.trans_le h)
    · exact Set.mem_Ioi.mpr (hb.trans_le h)).intervalIntegrable

/-- The exponential sum $\sum_{\omega(n) \le x} \omega(n)^{-it}$ along a real sequence
$\omega : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def primeExpSum (ω : ℕ → ℝ) (t x : ℝ) : ℂ :=
  ∑' n : ℕ, if ω n ≤ x then ((ω n : ℝ) : ℂ) ^ (-(t : ℂ) * I) else 0

/-- Definitional unfolding of `primeExpSum`. -/
theorem primeExpSum_def (ω : ℕ → ℝ) (t x : ℝ) :
    primeExpSum ω t x = ∑' n : ℕ, if ω n ≤ x then ((ω n : ℝ) : ℂ) ^ (-(t : ℂ) * I) else 0 := by
  rfl

/-- If every coordinate $\omega(n)$ strictly exceeds $x$, then `primeExpSum ω t x`
vanishes. -/
theorem primeExpSum_eq_zero_of_forall_gt {ω : ℕ → ℝ} {t x : ℝ} (h : ∀ n : ℕ, x < ω n) :
    primeExpSum ω t x = 0 := by
  rw [primeExpSum_def]; simp [not_le.mpr (h _)]

/-- When all coordinates with index $n \ge k$ strictly exceed $x$, `primeExpSum ω t x`
reduces to a finite sum over `Finset.range k`. -/
theorem primeExpSum_eq_sum_range {ω : ℕ → ℝ} {t x : ℝ} {k : ℕ}
    (hk : ∀ n : ℕ, k ≤ n → x < ω n) :
    primeExpSum ω t x =
      ∑ n ∈ Finset.range k, if ω n ≤ x then ((ω n : ℝ) : ℂ) ^ (-(t : ℂ) * I) else 0 := by
  rw [primeExpSum_def]
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  exact ite_eq_right (not_le.mpr (hk n hn))

/-- Negating the frequency parameter $t$ conjugates `primeExpSum` when all coordinates of
$\omega$ are strictly positive. -/
theorem primeExpSum_neg {ω : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < ω n) (t x : ℝ) :
    primeExpSum ω (-t) x = star (primeExpSum ω t x) := by
  rw [primeExpSum_def, primeExpSum_def]
  change (∑' n : ℕ, if ω n ≤ x then ((ω n : ℝ) : ℂ) ^ (-((-t : ℝ) : ℂ) * I) else 0) =
    Complex.conjCLE (∑' n : ℕ, if ω n ≤ x then ((ω n : ℝ) : ℂ) ^ (-(t : ℂ) * I) else 0)
  rw [Complex.conjCLE.map_tsum]
  congr 1 with n
  split_ifs with hle
  · exact (star_cpow_neg_mul_I (hpos n) t).symm
  · simp

/-- The continuous logarithmic-integral exponential model
$\int_{\mathrm{liNode}(1)}^x u^{-it}\,\mathrm{modLiIntegrand}(u)\,du$. -/
noncomputable def modLiExpInt (t x : ℝ) : ℂ :=
  ∫ u in liNode 1..x, ((u : ℝ) : ℂ) ^ (-(t : ℂ) * I) * (modLiIntegrand u : ℂ)

/-- Definitional unfolding of `modLiExpInt`. -/
theorem modLiExpInt_def (t x : ℝ) :
    modLiExpInt t x =
      ∫ u in liNode 1..x, ((u : ℝ) : ℂ) ^ (-(t : ℂ) * I) * (modLiIntegrand u : ℂ) := by rfl

/-- At $x = \mathrm{liNode}(1)$, `modLiExpInt t (liNode 1)` vanishes. -/
@[simp, grind =]
theorem modLiExpInt_liNode_one (t : ℝ) : modLiExpInt t (liNode 1) = 0 := by
  rw [modLiExpInt_def, intervalIntegral.integral_same]

/-- At frequency $t = 0$ and $x > 0$, `modLiExpInt 0 x` equals $\mathrm{modLi}(x) - 1$. -/
theorem modLiExpInt_zero {x : ℝ} (hx : 0 < x) :
    modLiExpInt 0 x = ((modLi x - 1 : ℝ) : ℂ) := by
  rw [modLiExpInt_def]
  have h0 : ∀ u : ℝ,
      ((u : ℝ) : ℂ) ^ (-(0 : ℂ) * I) * (modLiIntegrand u : ℂ) = (modLiIntegrand u : ℂ) := by
    intro u; simp
  simp_rw [Complex.ofReal_zero, h0, intervalIntegral.integral_ofReal]
  congr 1
  have hint2 : IntervalIntegrable modLiIntegrand volume (liNode 1) x := by
    refine (continuousOn_modLiIntegrand.mono fun _ hu ↦ ?_).intervalIntegrable
    rw [Set.mem_uIcc] at hu
    rcases hu with ⟨h, _⟩ | ⟨h, _⟩
    · exact Set.mem_Ioi.mpr ((liNode_pos 1).trans_le h)
    · exact Set.mem_Ioi.mpr (hx.trans_le h)
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_modLiIntegrand (liNode_pos 1)) hint2
  rw [← modLi_eq_integral_modLiIntegrand, ← modLi_eq_integral_modLiIntegrand, modLi_liNode,
    Nat.cast_one] at h1
  linarith

/-- Negating the frequency parameter $t$ conjugates `modLiExpInt t x` for $x > 0$. -/
theorem modLiExpInt_neg (t : ℝ) {x : ℝ} (hx : 0 < x) :
    modLiExpInt (-t) x = star (modLiExpInt t x) := by
  rw [modLiExpInt_def, modLiExpInt_def]
  change (∫ u in liNode 1..x, ((u : ℝ) : ℂ) ^ (-((-t : ℝ) : ℂ) * I) * (modLiIntegrand u : ℂ)) =
    Complex.conjCLE.toContinuousLinearMap
      (∫ u in liNode 1..x, ((u : ℝ) : ℂ) ^ (-(t : ℂ) * I) * (modLiIntegrand u : ℂ))
  rw [← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
    (intervalIntegrable_cpow_mul_modLiIntegrand t (liNode_pos 1) hx)]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  have hu_pos : 0 < u := by
    rw [Set.mem_uIcc] at hu
    rcases hu with ⟨h, _⟩ | ⟨h, _⟩
    · exact (liNode_pos 1).trans_le h
    · exact hx.trans_le h
  change ((u : ℝ) : ℂ) ^ (-((-t : ℝ) : ℂ) * I) * (modLiIntegrand u : ℂ) =
    star (((u : ℝ) : ℂ) ^ (-(t : ℂ) * I) * (modLiIntegrand u : ℂ))
  rw [star_mul', star_cpow_neg_mul_I hu_pos t, Complex.star_def, Complex.conj_ofReal, mul_comm]

/-- For $0 < a \le b$, the increment of `modLiExpInt t` over $[a, b]$ has norm at most
$\mathrm{modLi}(b) - \mathrm{modLi}(a)$. -/
theorem norm_modLiExpInt_sub_le (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖modLiExpInt t b - modLiExpInt t a‖ ≤ modLi b - modLi a := by
  have hb : 0 < b := ha.trans_le hab
  have hsub : modLiExpInt t b - modLiExpInt t a =
      ∫ u in a..b, ((u : ℝ) : ℂ) ^ (-(t : ℂ) * I) * (modLiIntegrand u : ℂ) := by
    rw [modLiExpInt_def, modLiExpInt_def,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_cpow_mul_modLiIntegrand t (liNode_pos 1) ha)
        (intervalIntegrable_cpow_mul_modLiIntegrand t ha hb), add_sub_cancel_left]
  have hint_real : IntervalIntegrable modLiIntegrand volume a b :=
    (continuousOn_modLiIntegrand.mono fun _ hu ↦ by
      rw [Set.uIcc_of_le hab] at hu; exact Set.mem_Ioi.mpr (ha.trans_le hu.1)).intervalIntegrable
  rw [hsub]
  calc ‖∫ u in a..b, ((u : ℝ) : ℂ) ^ (-(t : ℂ) * I) * (modLiIntegrand u : ℂ)‖
      ≤ ∫ u in a..b, modLiIntegrand u := by
        refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun u hu ↦ ?_)
          hint_real
        have hu_pos : 0 < u := ha.trans hu.1
        rw [norm_mul, norm_cpow_neg_mul_I hu_pos t, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (modLiIntegrand_pos hu_pos)]
    _ = modLi b - modLi a := by
        have hli := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_modLiIntegrand ha) hint_real
        rw [← modLi_eq_integral_modLiIntegrand, ← modLi_eq_integral_modLiIntegrand] at hli
        linarith

/-- The discrepancy $\sum_{\omega(n) \le x} \omega(n)^{-it} -
\int_{\mathrm{liNode}(1)}^x u^{-it}\,\mathrm{modLiIntegrand}(u)\,du$. -/
noncomputable def primeExpSumDiff (ω : ℕ → ℝ) (t x : ℝ) : ℂ :=
  primeExpSum ω t x - modLiExpInt t x

/-- Definitional unfolding of `primeExpSumDiff`. -/
theorem primeExpSumDiff_def (ω : ℕ → ℝ) (t x : ℝ) :
    primeExpSumDiff ω t x = primeExpSum ω t x - modLiExpInt t x := by rfl

/-- Negating the frequency parameter $t$ conjugates `primeExpSumDiff ω t x` when $x > 0$
and every $\omega(n) > 0$. -/
theorem primeExpSumDiff_neg {ω : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < ω n) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    primeExpSumDiff ω (-t) x = star (primeExpSumDiff ω t x) := by
  rw [primeExpSumDiff_def, primeExpSumDiff_def, primeExpSum_neg hpos t x, modLiExpInt_neg t hx,
    star_sub]

/-- Symmetry of the discrepancy norm under frequency negation $t \mapsto -t$ when $x > 0$ and
every $\omega(n) > 0$. -/
theorem norm_primeExpSumDiff_neg {ω : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < ω n) (t : ℝ) {x : ℝ}
    (hx : 0 < x) :
    ‖primeExpSumDiff ω (-t) x‖ = ‖primeExpSumDiff ω t x‖ := by
  rw [primeExpSumDiff_neg hpos t hx, norm_star]

/-- The bad exponential-sum concentration event $A_{k, m}$ on sample sequences
$\omega : \mathbb{N} \to \mathbb{R}$. -/
def badExpSumEvent (k m : ℕ) : Set (ℕ → ℝ) :=
  {ω : ℕ → ℝ |
    8 * Real.sqrt (liNode k / Real.log (liNode k)) *
        (Real.sqrt (Real.log (liNode k)) + Real.sqrt (Real.log (m : ℝ))) ≤
      ‖(∑ n ∈ Finset.range k, ((ω n : ℝ) : ℂ) ^ (-((m : ℂ) * I))) -
        ∫ u in liNode 1..liNode k,
          ((u : ℝ) : ℂ) ^ (-((m : ℂ) * I)) * (modLiIntegrand u : ℂ)‖}

/-- Definitional unfolding of `badExpSumEvent`. -/
theorem badExpSumEvent_def (k m : ℕ) :
    badExpSumEvent k m =
      {ω : ℕ → ℝ |
        8 * Real.sqrt (liNode k / Real.log (liNode k)) *
            (Real.sqrt (Real.log (liNode k)) + Real.sqrt (Real.log (m : ℝ))) ≤
          ‖(∑ n ∈ Finset.range k, ((ω n : ℝ) : ℂ) ^ (-((m : ℂ) * I))) -
            ∫ u in liNode 1..liNode k,
              ((u : ℝ) : ℂ) ^ (-((m : ℂ) * I)) * (modLiIntegrand u : ℂ)‖} := by rfl

/-- Membership characterization for `badExpSumEvent`. -/
@[simp, grind =]
theorem mem_badExpSumEvent_iff {k m : ℕ} {ω : ℕ → ℝ} :
    ω ∈ badExpSumEvent k m ↔
      8 * Real.sqrt (liNode k / Real.log (liNode k)) *
          (Real.sqrt (Real.log (liNode k)) + Real.sqrt (Real.log (m : ℝ))) ≤
        ‖(∑ n ∈ Finset.range k, ((ω n : ℝ) : ℂ) ^ (-((m : ℂ) * I))) -
          ∫ u in liNode 1..liNode k,
            ((u : ℝ) : ℂ) ^ (-((m : ℂ) * I)) * (modLiIntegrand u : ℂ)‖ := by
  rfl

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp

private lemma lhs_badExpSumEvent_one_one :
    8 * Real.sqrt (liNode 1 / Real.log (liNode 1)) *
        (Real.sqrt (Real.log (liNode 1)) + Real.sqrt (Real.log (1 : ℕ))) =
      8 * Real.sqrt (liNode 1) := by
  have hlog_pos : 0 < Real.log (liNode 1) := Real.log_pos (one_lt_liNode_succ 0)
  rw [Nat.cast_one, Real.log_one, Real.sqrt_zero, add_zero, mul_assoc,
    ← Real.sqrt_mul (div_nonneg (liNode_pos 1).le hlog_pos.le), div_mul_cancel₀ _ hlog_pos.ne']

private lemma liNode_one_lt_four : liNode 1 < 4 := by
  have hmod4 : 1 < modLi 4 := by
    rw [modLi_eq_integral_modLiIntegrand]
    calc (1 : ℝ) < (4 - 1) * (3 / 8) := by norm_num
      _ = ∫ _ in (1 : ℝ)..4, (3 / 8 : ℝ) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ u in (1 : ℝ)..4, modLiIntegrand u := by
          refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
            (intervalIntegrable_modLiIntegrand (by norm_num)) fun u hu ↦ ?_
          rcases eq_or_lt_of_le hu.1 with rfl | hu1
          · simp; norm_num
          · rw [modLiIntegrand_of_ne_one hu1.ne']
            have hu_pos : 0 < u := by linarith
            have hsu_le : Real.sqrt u ≤ 2 :=
              (Real.sqrt_le_sqrt hu.2).trans_eq sqrt_four_eq_two
            have hlog_le : Real.log u ≤ 2 * (Real.sqrt u - 1) := by
              have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)
              rw [show Real.log u = 2 * Real.log (Real.sqrt u) by
                rw [Real.log_sqrt hu_pos.le]; ring]
              linarith
            have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
            have hsub_pos : 0 < Real.sqrt u - 1 := by
              have : (1 : ℝ) < Real.sqrt u := by simpa using Real.sqrt_lt_sqrt zero_le_one hu1
              linarith
            have hnum : 3 * (2 * (Real.sqrt u - 1)) ≤ 8 * (1 - u⁻¹) := by
              have hquad : 3 * u ≤ 4 * (Real.sqrt u + 1) := by nlinarith
              have h1 : 3 * (2 * (Real.sqrt u - 1)) * u ≤ 8 * (u - 1) := by nlinarith
              have h2 : 8 * (1 - u⁻¹) * u = 8 * (u - 1) := by field_simp [hu_pos.ne']
              nlinarith
            rw [div_le_div_iff₀ (by norm_num) (Real.log_pos hu1)]; linarith
  by_contra! hge
  have hmono := strictMonoOn_modLi.monotoneOn (by norm_num : (0 : ℝ) < 4) (liNode_pos 1) hge
  rw [modLi_liNode, Nat.cast_one] at hmono; linarith

/-- Positive non-vacuity witness for `badExpSumEvent`: the constant sequence $-1$ lies in
`badExpSumEvent 1 1`. -/
theorem const_neg_one_mem_badExpSumEvent_one_one :
    (fun _ : ℕ ↦ (-1 : ℝ)) ∈ badExpSumEvent 1 1 := by
  rw [mem_badExpSumEvent_iff, lhs_badExpSumEvent_one_one, Finset.sum_range_one,
    intervalIntegral.integral_same, sub_zero, Nat.cast_one, one_mul,
    Complex.ofReal_neg, Complex.ofReal_one]
  have hcpow : ((-1 : ℂ) ^ (-I)) = Complex.exp (Real.pi : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0), Complex.log_neg_one]
    congr 1; simp [mul_assoc]
  rw [hcpow, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hsqrt_lt : Real.sqrt (liNode 1) < 2 :=
    (Real.sqrt_lt_sqrt (liNode_pos 1).le liNode_one_lt_four).trans_eq sqrt_four_eq_two
  have hexp3 : (16 : ℝ) < Real.exp 3 := by
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
  linarith [Real.exp_lt_exp.mpr Real.pi_gt_three]

/-- Negative non-vacuity witness for `badExpSumEvent`: the constant sequence $1$ does not
lie in `badExpSumEvent 1 1`. -/
theorem const_one_notMem_badExpSumEvent_one_one :
    (fun _ : ℕ ↦ (1 : ℝ)) ∉ badExpSumEvent 1 1 := by
  rw [mem_badExpSumEvent_iff, lhs_badExpSumEvent_one_one, Finset.sum_range_one,
    intervalIntegral.integral_same, sub_zero, Nat.cast_one, one_mul,
    Complex.ofReal_one, Complex.one_cpow, norm_one]
  have h1_lt : (1 : ℝ) < Real.sqrt (liNode 1) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one (one_lt_liNode_succ 0)
  linarith

/-! ### 2. Hoeffding Concentration and Borel--Cantelli Summability -/

private lemma integral_comp_eval_infinitePi {f : ℝ → ℝ} (hf : Measurable f) (n : ℕ) :
    ∫ ω, f (ω n) ∂Measure.infinitePi liNodeMeasure =
      ∫ u in liNode (n + 1)..liNode (n + 2), modLiIntegrand u * f u := by
  have h1 : ∫ ω, f (ω n) ∂Measure.infinitePi liNodeMeasure =
      ∫ u, f u ∂((Measure.infinitePi liNodeMeasure).map (fun ω : ℕ → ℝ ↦ ω n)) :=
    (integral_map (measurable_pi_apply n).aemeasurable hf.aestronglyMeasurable).symm
  rw [h1, Measure.infinitePi_map_eval liNodeMeasure n, integral_liNodeMeasure]
  simp only [smul_eq_mul]

private lemma modLiExpInt_succ_eq (m k : ℕ) :
    modLiExpInt (m : ℝ) (liNode (k + 1 + 1)) = modLiExpInt (m : ℝ) (liNode (k + 1)) +
      ∫ u in liNode (k + 1)..liNode (k + 2),
        ((u : ℝ) : ℂ) ^ (-((m : ℝ) : ℂ) * I) * (modLiIntegrand u : ℂ) := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_cpow_mul_modLiIntegrand (m : ℝ) (liNode_pos 1) (liNode_pos (k + 1)))
    (intervalIntegrable_cpow_mul_modLiIntegrand (m : ℝ) (liNode_pos (k + 1)) (liNode_pos (k + 2)))
  simpa only [modLiExpInt_def, add_assoc, one_add_one_eq_two] using hadd.symm

private lemma sum_integral_cos_log_eq_re (k m : ℕ) :
    (∑ n ∈ Finset.range k,
        ∫ ω, Real.cos ((m : ℝ) * Real.log (ω n)) ∂Measure.infinitePi liNodeMeasure) =
      (modLiExpInt (m : ℝ) (liNode (k + 1))).re := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, modLiExpInt_succ_eq, Complex.add_re,
      integral_comp_eval_infinitePi (f := fun u : ℝ ↦ Real.cos ((m : ℝ) * Real.log u))
        (by fun_prop) k]
    congr 1
    change (∫ u in liNode (k + 1)..liNode (k + 2),
        modLiIntegrand u * Real.cos ((m : ℝ) * Real.log u)) =
      Complex.reCLM (∫ u in liNode (k + 1)..liNode (k + 2),
        ((u : ℝ) : ℂ) ^ (-((m : ℝ) : ℂ) * I) * (modLiIntegrand u : ℂ))
    rw [← Complex.reCLM.intervalIntegral_comp_comm
      (intervalIntegrable_cpow_mul_modLiIntegrand (m : ℝ)
        (liNode_pos (k + 1)) (liNode_pos (k + 2)))]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (strictMono_liNode (Nat.lt_succ_self (k + 1))).le] at hu
    have hu_pos : 0 < u := (liNode_pos (k + 1)).trans_le hu.1
    change modLiIntegrand u * Real.cos ((m : ℝ) * Real.log u) =
      (((u : ℝ) : ℂ) ^ (-((m : ℝ) : ℂ) * I) * (modLiIntegrand u : ℂ)).re
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      cpow_neg_mul_I_re hu_pos (m : ℝ), mul_comm]

private lemma sum_integral_neg_sin_log_eq_im (k m : ℕ) :
    (∑ n ∈ Finset.range k,
        ∫ ω, -Real.sin ((m : ℝ) * Real.log (ω n)) ∂Measure.infinitePi liNodeMeasure) =
      (modLiExpInt (m : ℝ) (liNode (k + 1))).im := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, modLiExpInt_succ_eq, Complex.add_im,
      integral_comp_eval_infinitePi (f := fun u : ℝ ↦ -Real.sin ((m : ℝ) * Real.log u))
        (by fun_prop) k]
    congr 1
    change (∫ u in liNode (k + 1)..liNode (k + 2),
        modLiIntegrand u * -Real.sin ((m : ℝ) * Real.log u)) =
      Complex.imCLM (∫ u in liNode (k + 1)..liNode (k + 2),
        ((u : ℝ) : ℂ) ^ (-((m : ℝ) : ℂ) * I) * (modLiIntegrand u : ℂ))
    rw [← Complex.imCLM.intervalIntegral_comp_comm
      (intervalIntegrable_cpow_mul_modLiIntegrand (m : ℝ)
        (liNode_pos (k + 1)) (liNode_pos (k + 2)))]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (strictMono_liNode (Nat.lt_succ_self (k + 1))).le] at hu
    have hu_pos : 0 < u := (liNode_pos (k + 1)).trans_le hu.1
    change modLiIntegrand u * -Real.sin ((m : ℝ) * Real.log u) =
      (((u : ℝ) : ℂ) ^ (-((m : ℝ) : ℂ) * I) * (modLiIntegrand u : ℂ)).im
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      cpow_neg_mul_I_im hu_pos (m : ℝ), mul_comm]

private lemma measure_sum_centered_ge_le_infinitePi {f : ℝ → ℝ} (hf : Measurable f)
    (hbd : ∀ u : ℝ, f u ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Measure.infinitePi liNodeMeasure
      {ω : ℕ → ℝ | r / Real.sqrt 2 ≤
        ∑ n ∈ Finset.range k, (f (ω n) - ∫ ω', f (ω' n) ∂Measure.infinitePi liNodeMeasure)} ≤
      ENNReal.ofReal (Real.exp (-(r ^ 2) / (4 * (k : ℝ)))) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi liNodeMeasure
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ f (ω n) - ∫ ω', f (ω' n) ∂P
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (P := liNodeMeasure)
      (X := fun n u ↦ f u - ∫ ω', f (ω' n) ∂P) (fun _ ↦ hf.sub measurable_const)
  have hc : ((‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
    apply NNReal.coe_injective
    norm_num
  have hsubG : ∀ n < k, HasSubgaussianMGF (X n) 1 P := fun n _ ↦ by
    have h := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := P)
      (X := fun ω : ℕ → ℝ ↦ f (ω n)) (a := -1) (b := 1)
      (hf.comp (measurable_pi_apply n)).aemeasurable (ae_of_all _ fun ω ↦ hbd (ω n))
    rw [hc] at h
    exact h
  have htail := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hindep hsubG
    (div_nonneg hr (Real.sqrt_nonneg 2))
  have hexp : -((r / Real.sqrt 2) ^ 2) / (2 * (k : ℝ) * ((1 : ℝ≥0) : ℝ)) =
      -(r ^ 2) / (4 * (k : ℝ)) := by
    rw [div_pow, Real.sq_sqrt zero_le_two, NNReal.coe_one, mul_one]; ring
  rw [hexp] at htail
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal htail

private lemma measure_abs_sum_centered_ge_le_infinitePi {f : ℝ → ℝ} (hf : Measurable f)
    (hbd : ∀ u : ℝ, f u ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Measure.infinitePi liNodeMeasure
      {ω : ℕ → ℝ | r / Real.sqrt 2 ≤
        |∑ n ∈ Finset.range k, (f (ω n) - ∫ ω', f (ω' n) ∂Measure.infinitePi liNodeMeasure)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(r ^ 2) / (4 * (k : ℝ)))) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi liNodeMeasure
  let A : Set (ℕ → ℝ) := {ω : ℕ → ℝ | r / Real.sqrt 2 ≤
    ∑ n ∈ Finset.range k, (f (ω n) - ∫ ω', f (ω' n) ∂P)}
  let B : Set (ℕ → ℝ) := {ω : ℕ → ℝ | r / Real.sqrt 2 ≤
    ∑ n ∈ Finset.range k, ((-f) (ω n) - ∫ ω', (-f) (ω' n) ∂P)}
  have hsub : {ω : ℕ → ℝ | r / Real.sqrt 2 ≤
      |∑ n ∈ Finset.range k, (f (ω n) - ∫ ω', f (ω' n) ∂P)|} ⊆ A ∪ B := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    rcases le_abs.mp hω with hpos | hneg
    · exact Or.inl hpos
    · refine Or.inr ?_
      change r / Real.sqrt 2 ≤ ∑ n ∈ Finset.range k, ((-f) (ω n) - ∫ ω', (-f) (ω' n) ∂P)
      have heq : ∑ n ∈ Finset.range k, ((-f) (ω n) - ∫ ω', (-f) (ω' n) ∂P) =
          -(∑ n ∈ Finset.range k, (f (ω n) - ∫ ω', f (ω' n) ∂P)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [Pi.neg_apply, integral_neg]; ring
      rwa [heq]
  have hbd_neg : ∀ u : ℝ, (-f) u ∈ Set.Icc (-1 : ℝ) 1 := fun u ↦ by
    obtain ⟨h1, h2⟩ := hbd u
    exact ⟨by simp only [Pi.neg_apply]; linarith, by simp only [Pi.neg_apply]; linarith⟩
  have hA := measure_sum_centered_ge_le_infinitePi hf hbd k hr
  have hB := measure_sum_centered_ge_le_infinitePi hf.neg hbd_neg k hr
  calc P {ω : ℕ → ℝ | r / Real.sqrt 2 ≤
        |∑ n ∈ Finset.range k, (f (ω n) - ∫ ω', f (ω' n) ∂P)|}
      ≤ P (A ∪ B) := measure_mono hsub
    _ ≤ P A + P B := measure_union_le A B
    _ ≤ ENNReal.ofReal (Real.exp (-(r ^ 2) / (4 * (k : ℝ)))) +
        ENNReal.ofReal (Real.exp (-(r ^ 2) / (4 * (k : ℝ)))) := add_le_add hA hB
    _ = ENNReal.ofReal (2 * Real.exp (-(r ^ 2) / (4 * (k : ℝ)))) := by
        rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), two_mul]

/-- Quantitative Hoeffding concentration bound for `badExpSumEvent k m` under
`Measure.infinitePi liNodeMeasure` for all $k \ge 1$ and $m \ge 1$. -/
theorem measure_badExpSumEvent_le {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Measure.infinitePi liNodeMeasure (badExpSumEvent k m) ≤
      ENNReal.ofReal (4 * (liNode k) ^ (-4 : ℝ) * (m : ℝ) ^ (-4 : ℝ)) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi liNodeMeasure
  set x : ℝ := liNode k
  have hx_gt2 : 2 < x := two_lt_liNode_one.trans_le (strictMono_liNode.monotone hk)
  have hx_gt1 : 1 < x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hlogm_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  set B : ℝ := Real.sqrt (x / Real.log x) * (Real.sqrt (Real.log x) + Real.sqrt (Real.log (m : ℝ)))
  have hB_ge_one : 1 ≤ B := by
    have hsqrt_x : Real.sqrt (x / Real.log x) * Real.sqrt (Real.log x) = Real.sqrt x := by
      rw [← Real.sqrt_mul (div_nonneg hx_pos.le hlogx_pos.le), div_mul_cancel₀ _ hlogx_pos.ne']
    have h1 : Real.sqrt x ≤ B := by
      rw [← hsqrt_x]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    have h2 : (1 : ℝ) ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx_gt1.le
    exact h2.trans h1
  set r : ℝ := 8 * B - 1
  have hr_ge : 7 * B ≤ r := by linarith
  have hr_nonneg : 0 ≤ r := by linarith
  let fC : ℝ → ℝ := fun u ↦ Real.cos ((m : ℝ) * Real.log u)
  let fS : ℝ → ℝ := fun u ↦ -Real.sin ((m : ℝ) * Real.log u)
  let EC : Set (ℕ → ℝ) := {ω : ℕ → ℝ | r / Real.sqrt 2 ≤
    |∑ n ∈ Finset.range k, (fC (ω n) - ∫ ω', fC (ω' n) ∂P)|}
  let ES : Set (ℕ → ℝ) := {ω : ℕ → ℝ | r / Real.sqrt 2 ≤
    |∑ n ∈ Finset.range k, (fS (ω n) - ∫ ω', fS (ω' n) ∂P)|}
  let N : Set (ℕ → ℝ) := {ω : ℕ → ℝ | ¬ ∀ n : ℕ, liNode (n + 1) < ω n ∧ ω n < liNode (n + 2)}
  have hN_zero : P N = 0 := by simpa [N, P, ae_iff] using ae_mem_Ioo_liNode_infinitePi
  have htail_bound : ‖modLiExpInt (m : ℝ) (liNode (k + 1)) - modLiExpInt (m : ℝ) x‖ ≤ 1 := by
    have h := norm_modLiExpInt_sub_le (m : ℝ) hx_pos
      (strictMono_liNode (Nat.lt_succ_self k)).le
    rw [modLi_liNode, modLi_liNode, Nat.cast_succ] at h
    linarith
  have hsub : badExpSumEvent k m ⊆ EC ∪ ES ∪ N := by
    intro ω hω
    by_cases hIoo : ∀ n : ℕ, liNode (n + 1) < ω n ∧ ω n < liNode (n + 2)
    · left
      rw [mem_badExpSumEvent_iff] at hω
      let S : ℂ := ∑ n ∈ Finset.range k, ((ω n : ℝ) : ℂ) ^ (-((m : ℂ) * I))
      have hInt_eq :
          ∫ u in liNode 1..x, ((u : ℝ) : ℂ) ^ (-((m : ℂ) * I)) * (modLiIntegrand u : ℂ) =
            modLiExpInt (m : ℝ) x := by
        rw [modLiExpInt_def]; congr 1 with u; simp [neg_mul]
      have h8B : 8 * B ≤ ‖S - modLiExpInt (m : ℝ) x‖ := by
        simpa [S, hInt_eq, B, x, mul_assoc] using hω
      have htri : ‖S - modLiExpInt (m : ℝ) x‖ ≤
          ‖S - modLiExpInt (m : ℝ) (liNode (k + 1))‖ +
            ‖modLiExpInt (m : ℝ) (liNode (k + 1)) - modLiExpInt (m : ℝ) x‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le
          (S - modLiExpInt (m : ℝ) (liNode (k + 1)))
          (modLiExpInt (m : ℝ) (liNode (k + 1)) - modLiExpInt (m : ℝ) x)
      set z : ℂ := S - modLiExpInt (m : ℝ) (liNode (k + 1))
      have hz_ge : r ≤ ‖z‖ := by linarith
      have hz_re : z.re = ∑ n ∈ Finset.range k, (fC (ω n) - ∫ ω', fC (ω' n) ∂P) := by
        rw [Finset.sum_sub_distrib, sum_integral_cos_log_eq_re k m]
        dsimp only [z, S]
        rw [Complex.sub_re, Complex.re_sum]
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simpa [fC, neg_mul] using cpow_neg_mul_I_re ((liNode_pos (n + 1)).trans (hIoo n).1) (m : ℝ)
      have hz_im : z.im = ∑ n ∈ Finset.range k, (fS (ω n) - ∫ ω', fS (ω' n) ∂P) := by
        rw [Finset.sum_sub_distrib, sum_integral_neg_sin_log_eq_im k m]
        dsimp only [z, S]
        rw [Complex.sub_im, Complex.im_sum]
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simpa [fS, neg_mul] using cpow_neg_mul_I_im ((liNode_pos (n + 1)).trans (hIoo n).1) (m : ℝ)
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have hre_lt : |z.re| < r / Real.sqrt 2 := by rw [hz_re]; exact lt_of_not_ge hnot.1
      have him_lt : |z.im| < r / Real.sqrt 2 := by rw [hz_im]; exact lt_of_not_ge hnot.2
      have hre_sq : z.re ^ 2 < r ^ 2 / 2 := by
        have h : |z.re| ^ 2 < (r / Real.sqrt 2) ^ 2 := by nlinarith [abs_nonneg z.re]
        rwa [sq_abs, div_pow, Real.sq_sqrt zero_le_two] at h
      have him_sq : z.im ^ 2 < r ^ 2 / 2 := by
        have h : |z.im| ^ 2 < (r / Real.sqrt 2) ^ 2 := by nlinarith [abs_nonneg z.im]
        rwa [sq_abs, div_pow, Real.sq_sqrt zero_le_two] at h
      have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hle_sq : r ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      linarith
    · exact Or.inr hIoo
  have hP_le : P (badExpSumEvent k m) ≤
      ENNReal.ofReal (4 * Real.exp (-(r ^ 2) / (4 * (k : ℝ)))) := by
    have hEC := measure_abs_sum_centered_ge_le_infinitePi (f := fC) (by fun_prop)
      (fun u ↦ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) k hr_nonneg
    have hES := measure_abs_sum_centered_ge_le_infinitePi (f := fS) (by fun_prop)
      (fun u ↦ ⟨by linarith [Real.sin_le_one ((m : ℝ) * Real.log u)],
        by linarith [Real.neg_one_le_sin ((m : ℝ) * Real.log u)]⟩) k hr_nonneg
    calc P (badExpSumEvent k m)
        ≤ P (EC ∪ ES ∪ N) := measure_mono hsub
      _ ≤ P (EC ∪ ES) + P N := measure_union_le _ _
      _ = P (EC ∪ ES) := by rw [hN_zero, add_zero]
      _ ≤ P EC + P ES := measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 * Real.exp (-(r ^ 2) / (4 * (k : ℝ)))) +
          ENNReal.ofReal (2 * Real.exp (-(r ^ 2) / (4 * (k : ℝ)))) := add_le_add hEC hES
      _ = ENNReal.ofReal (4 * Real.exp (-(r ^ 2) / (4 * (k : ℝ)))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  refine hP_le.trans (ENNReal.ofReal_le_ofReal ?_)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hk_le : (k : ℝ) ≤ 3 * x / Real.log x := by
    simpa [x] using modLi_le_three_mul_div_log_of_one_lt hx_gt1
  have hr_sq : 49 * (x / Real.log x) * (Real.log x + Real.log (m : ℝ)) ≤ r ^ 2 := by
    have hB_sq : B ^ 2 = (x / Real.log x) *
        (Real.sqrt (Real.log x) + Real.sqrt (Real.log (m : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hx_pos.le hlogx_pos.le)]
    have hsum_le : Real.log x + Real.log (m : ℝ) ≤
        (Real.sqrt (Real.log x) + Real.sqrt (Real.log (m : ℝ))) ^ 2 := by
      rw [add_sq, Real.sq_sqrt hlogx_pos.le, Real.sq_sqrt hlogm_nonneg]
      linarith [mul_nonneg (Real.sqrt_nonneg (Real.log x)) (Real.sqrt_nonneg (Real.log (m : ℝ)))]
    have h49 : 49 * B ^ 2 ≤ r ^ 2 := by nlinarith
    rw [hB_sq] at h49
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans (by linarith)
  have hfrac : 4 * (Real.log x + Real.log (m : ℝ)) ≤ r ^ 2 / (4 * (k : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h4k : 4 * (k : ℝ) ≤ 12 * (x / Real.log x) := by
      rw [show 3 * x / Real.log x = 3 * (x / Real.log x) by ring] at hk_le; linarith
    have hstep : 4 * (Real.log x + Real.log (m : ℝ)) * (4 * (k : ℝ)) ≤
        48 * (x / Real.log x) * (Real.log x + Real.log (m : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left h4k
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (add_nonneg hlogx_pos.le hlogm_nonneg))
      linarith
    have hdiff : 0 ≤ (x / Real.log x) * (Real.log x + Real.log (m : ℝ)) :=
      mul_nonneg (div_nonneg hx_pos.le hlogx_pos.le) (add_nonneg hlogx_pos.le hlogm_nonneg)
    linarith
  have hexp_le : Real.exp (-(r ^ 2) / (4 * (k : ℝ))) ≤ x ^ (-4 : ℝ) * (m : ℝ) ^ (-4 : ℝ) := by
    rw [Real.rpow_def_of_pos hx_pos, Real.rpow_def_of_pos hm_pos, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
  linarith

/-- Borel--Cantelli summability: the probabilities of `badExpSumEvent (k + 1) (m + 1)`
under `Measure.infinitePi liNodeMeasure` have finite double sum over
$(k, m) \in \mathbb{N} \times \mathbb{N}$. -/
theorem tsum_measure_badExpSumEvent_lt_top :
    (∑' p : ℕ × ℕ, Measure.infinitePi liNodeMeasure (badExpSumEvent (p.1 + 1) (p.2 + 1))) < ⊤ := by
  have hle : (∑' p : ℕ × ℕ, Measure.infinitePi liNodeMeasure (badExpSumEvent (p.1 + 1) (p.2 + 1))) ≤
      ∑' p : ℕ × ℕ,
        ENNReal.ofReal 4 *
          ENNReal.ofReal ((liNode (p.1 + 1)) ^ (-4 : ℝ)) *
          ENNReal.ofReal (((p.2 + 1 : ℕ) : ℝ) ^ (-4 : ℝ)) := by
    refine tsum_le_tsum fun p ↦ ?_
    refine (measure_badExpSumEvent_le (Nat.succ_pos p.1) (Nat.succ_pos p.2)).trans_eq ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.rpow_nonneg (liNode_pos _).le _)),
      ENNReal.ofReal_mul (by norm_num)]
  have hprod :
      (∑' p : ℕ × ℕ,
        ENNReal.ofReal 4 *
          ENNReal.ofReal ((liNode (p.1 + 1)) ^ (-4 : ℝ)) *
          ENNReal.ofReal (((p.2 + 1 : ℕ) : ℝ) ^ (-4 : ℝ))) =
      ENNReal.ofReal 4 *
        (∑' k : ℕ, ENNReal.ofReal ((liNode (k + 1)) ^ (-4 : ℝ))) *
        (∑' m : ℕ, ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ (-4 : ℝ))) := by
    rw [tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  have hsum_k : (∑' k : ℕ, ENNReal.ofReal ((liNode (k + 1)) ^ (-4 : ℝ))) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ Real.rpow_nonneg (liNode_pos (k + 1)).le _)
      (summable_liNode_succ_rpow_neg (by norm_num : (1 : ℝ) < 4))]
    exact ENNReal.ofReal_lt_top
  have hsum_m_real : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (-4 : ℝ)) :=
    (summable_nat_add_iff (f := fun m : ℕ ↦ (m : ℝ) ^ (-4 : ℝ)) 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num))
  have hsum_m : (∑' m : ℕ, ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ (-4 : ℝ))) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      hsum_m_real]
    exact ENNReal.ofReal_lt_top
  exact hle.trans_lt (hprod.symm ▸
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum_k) hsum_m)

/-- First Borel--Cantelli conclusion: almost surely under
`Measure.infinitePi liNodeMeasure`, only finitely many pairs
$(k, m) \in \mathbb{N} \times \mathbb{N}$ satisfy
$\omega \in \mathrm{badExpSumEvent}(k + 1, m + 1)$. -/
theorem ae_finite_badExpSumEvent_infinitePi :
    ∀ᵐ ω ∂Measure.infinitePi liNodeMeasure,
      {p : ℕ × ℕ | ω ∈ badExpSumEvent (p.1 + 1) (p.2 + 1)}.Finite :=
  MeasureTheory.ae_finite_setOfPred_mem tsum_measure_badExpSumEvent_lt_top.ne


end Papers.arxiv_2301_11782
