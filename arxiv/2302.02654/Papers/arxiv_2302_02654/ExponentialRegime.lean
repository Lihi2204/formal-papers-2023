module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Mocherla, Lingling Lao, Dan E.
   Browne, "Extending Matchgate Simulation Methods to Universal Quantum Circuits",
   arXiv:2302.02654v1, https://arxiv.org/abs/2302.02654v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2302_02654.CircuitSim

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.CDF
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Exponential-Regime Bounds, Appendix Theorem 8 CLT Repair, and Corollary 3

This module formalizes Section 4.2 (Corollary 3) and Appendix A.1 (Theorem 8) of *Extending
Matchgate Simulation Methods to Universal Quantum Circuits* (`arXiv:2302.02654`):

* **Pascal identities & exponential upper bound** (`sum_even_choose_eq_sum_choose_pred`,
  `evenBinomPartialSum_add_eq_sum_choose_pred`, `evenBinomPartialSum_lt_two_pow`,
  `sum_even_choose_half_odd`, `main.tex:714, 802`).
* **Appendix Theorem 8** (`main.tex:805-823`):
  - Compiling counterexamples disproving both the finite-$n$ equality (`main.tex:807`,
    `not_evenBinomPartialSum_eq_normalCDF`) and the finite-$n$ upper bound (`main.tex:822`,
    `not_evenBinomPartialSum_le_normalCDF`).
  - Sharp uniform Central Limit Theorem repair
    (`tendsto_uniform_evenBinomPartialSum_div_two_pow_sub_stdNormalCDF` and
    `tendsto_evenBinomPartialSum_div_two_pow_sub_stdNormalCDF`) proved via Mathlib's CLT
    (`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum`), TauCeti's CDF convergence
    (`MeasureTheory.TendstoInDistribution.tendsto_cdf_of_continuousAt`), and Pólya's theorem.
* **Section 4.2 Corollary 3** (`main.tex:719-721`):
  `two_pow_mul_stdNormalCDF_eq`, `not_two_pow_mul_stdNormalCDF_eq_sub_logb`,
  `chiGeneral_isEquivalent_exp`, `chiGeneral_isBigO_exp`, and `chiGeneral_isBigO_exp_literal`.
-/

public section

namespace Papers.arxiv_2302_02654

open scoped ENNReal NNReal
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics

/-! ### Exact Pascal identities and exponential upper bound (`main.tex:714, 802`) -/

/-- Exact Pascal identity converting a prefix sum of even binomial coefficients of $2n$ into a
prefix sum of all binomial coefficients of $2n - 1$:
$$\sum_{j=0}^{k} \binom{2n}{2j} = \sum_{r=0}^{2k} \binom{2n-1}{r} \quad (n \ge 1).$$ -/
theorem sum_even_choose_eq_sum_choose_pred {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (2 * n).choose (2 * j) =
      ∑ r ∈ Finset.range (2 * k + 1), (2 * n - 1).choose r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h2n : 2 * n = (2 * n - 1) + 1 := by omega
    have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hchoose : (2 * n).choose (2 * (k + 1)) =
        (2 * n - 1).choose (2 * k + 1) + (2 * n - 1).choose (2 * k + 2) := by
      conv_lhs => rw [h2n, h2k]
      rw [Nat.choose_succ_succ]
    rw [hchoose]
    conv_rhs =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Finset.sum_range_succ,
        show 2 * k + 2 = (2 * k + 1) + 1 by omega, Finset.sum_range_succ]
    rw [add_assoc]

/-- Reindexing `evenBinomPartialSum n m` as $\sum_{j=2}^{m+1} \binom{2n}{2j}$. -/
theorem evenBinomPartialSum_eq_sum_Icc_two (n m : ℕ) :
    evenBinomPartialSum n m = ∑ j ∈ Finset.Icc 2 (m + 1), (2 * n).choose (2 * j) := by
  rw [evenBinomPartialSum_eq_sum]
  refine Finset.sum_bij (fun s _ ↦ m + 2 - s) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_Icc] at hs ⊢
    omega
  · intro s₁ hs₁ s₂ hs₂ heq
    simp only [Finset.mem_Icc] at hs₁ hs₂
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    refine ⟨m + 2 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    congr 1
    omega

/-- Exact relation between `evenBinomPartialSum n m` and the binomial prefix sum
$\sum_{r=0}^{2m+2} \binom{2n-1}{r}$:
$$\mathrm{evenBinomPartialSum}(n, m) + 1 + \binom{2n}{2} = \sum_{r=0}^{2m+2} \binom{2n-1}{r}.$$ -/
theorem evenBinomPartialSum_add_eq_sum_choose_pred {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    evenBinomPartialSum n m + 1 + (2 * n).choose 2 =
      ∑ r ∈ Finset.range (2 * m + 3), (2 * n - 1).choose r := by
  have h1 := sum_even_choose_eq_sum_choose_pred hn (m + 1)
  have hsplit : ∑ j ∈ Finset.range (m + 2), (2 * n).choose (2 * j) =
      (2 * n).choose 0 + (2 * n).choose 2 +
        ∑ j ∈ Finset.Icc 2 (m + 1), (2 * n).choose (2 * j) := by
    have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 (m + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      simp only [Finset.mem_Icc] at hx2
      omega
    have hunion : ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 (m + 1) = Finset.range (m + 2) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc,
        Finset.mem_range]
      omega
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_pair (by decide)]
  rw [show 2 * m + 3 = 2 * (m + 1) + 1 by omega, ← h1, hsplit,
    ← evenBinomPartialSum_eq_sum_Icc_two, Nat.choose_zero_right]
  omega

/-- Unconditional strict upper bound $\mathrm{evenBinomPartialSum}(n, m) < 2^{2n - 1}$ for all
$n \ge 1$ and $m \in \mathbb{N}$ (`main.tex:714, 802`). -/
theorem evenBinomPartialSum_lt_two_pow {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    evenBinomPartialSum n m < 2 ^ (2 * n - 1) := by
  have heq := evenBinomPartialSum_add_eq_sum_choose_pred hn m
  have hle : ∑ r ∈ Finset.range (2 * m + 3), (2 * n - 1).choose r ≤
      ∑ r ∈ Finset.range (2 * n), (2 * n - 1).choose r := by
    by_cases h : 2 * m + 3 ≤ 2 * n
    · exact Finset.sum_le_sum_of_subset (Finset.range_mono h)
    · have hsub : Finset.range (2 * n) ⊆ Finset.range (2 * m + 3) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_sdiff hsub]
      have hzero : ∑ r ∈ Finset.range (2 * m + 3) \ Finset.range (2 * n),
          (2 * n - 1).choose r = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        simp only [Finset.mem_sdiff, Finset.mem_range] at hr
        exact Nat.choose_eq_zero_of_lt (by omega)
      omega
  have htot : ∑ r ∈ Finset.range (2 * n), (2 * n - 1).choose r = 2 ^ (2 * n - 1) := by
    rw [show 2 * n = (2 * n - 1) + 1 by omega]
    exact Nat.sum_range_choose (2 * n - 1)
  omega

/-- Half of the even binomial coefficients of $4k + 2$ sum to $2^{4k}$ (`main.tex:802`). -/
theorem sum_even_choose_half_odd (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (4 * k + 2).choose (2 * j) = 2 ^ (4 * k) := by
  have h1 := sum_even_choose_eq_sum_choose_pred (n := 2 * k + 1) (by omega) k
  rw [show 2 * (2 * k + 1) = 4 * k + 2 by omega,
    show 4 * k + 2 - 1 = 2 * (2 * k) + 1 by omega] at h1
  rw [h1, Nat.sum_range_choose_halfway (2 * k)]
  calc
    4 ^ (2 * k) = (2 ^ 2) ^ (2 * k) := by norm_num
    _ = 2 ^ (2 * (2 * k)) := by rw [← pow_mul]
    _ = 2 ^ (4 * k) := by ring_nf

/-! ### Appendix Theorem 8: counterexamples (`main.tex:805-823`) -/

/-- **Counterexample to the finite-$n$ equality in Appendix Theorem 8** (`main.tex:807`):
for $n = 5$ and $m = 1 = m_c(5)$ ($m_c(5) \le m \le 5 - 2$),
$\mathrm{evenBinomPartialSum}(5, 1) = 210 < 256 = 2^9 \Phi(0) < 2^9 \Phi(\sqrt{8/5} \cdot 0.5)$. -/
theorem not_evenBinomPartialSum_eq_normalCDF :
    criticalM 5 ≤ 1 ∧ 1 ≤ 5 - 2 ∧
      (evenBinomPartialSum 5 1 : ℝ) ≠
        (2 : ℝ) ^ (2 * 5 - 1) *
          stdNormalCDF (Real.sqrt (8 / (5 : ℝ)) * ((1 : ℝ) - (criticalM 5 : ℝ) + 1 / 2)) := by
  have hmc : criticalM 5 = 1 := by rw [criticalM_eq_div_sub_one]
  have hsum : evenBinomPartialSum 5 1 = 210 := by
    rw [evenBinomPartialSum_eq_sum]
    decide
  refine ⟨by omega, by omega, ?_⟩
  rw [hsum, hmc, stdNormalCDF_eq_cdf]
  have harg : (0 : ℝ) < Real.sqrt (8 / (5 : ℝ)) * ((1 : ℝ) - ((1 : ℕ) : ℝ) + 1 / 2) := by
    norm_num
  have hcdf_gt : (1 / 2 : ℝ) <
      cdf (gaussianReal 0 1) (Real.sqrt (8 / (5 : ℝ)) * ((1 : ℝ) - ((1 : ℕ) : ℝ) + 1 / 2)) := by
    have hlt := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero harg
    rwa [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hlt
  intro heq
  have h29 : (2 : ℝ) ^ (2 * 5 - 1) = 512 := by norm_num
  have h210 : ((210 : ℕ) : ℝ) = 210 := by norm_num
  rw [h29, h210] at heq
  linarith

private lemma exp_neg_le_quadratic {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (-1 + x + Real.exp (-x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      have hp := (hasDerivAt_pow 2 x).div_const 2
      simpa [pow_one] using hp
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    have h4 := (h1.fun_add h2).fun_sub h3
    convert h4 using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun x ↦
        (hf_deriv x).continuousAt).continuousOn
    · exact fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hf_deriv x).deriv]
      have h := Real.add_one_le_exp (-x)
      linarith
  have h0 : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [f, neg_zero, Real.exp_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero,
    add_zero, sub_self] at h0
  linarith

/-- **Counterexample to the finite-$n$ upper bound in Appendix Theorem 8**
(`main.tex:822`): for $n = 8$ and $m = 3 = m_c(8)$ ($m_c(8) \le m \le 8 - 2$),
$\mathrm{evenBinomPartialSum}(8, 3) = 22698 > 2^{15} \Phi(0.5) \approx 22657.84$. -/
theorem not_evenBinomPartialSum_le_normalCDF :
    criticalM 8 ≤ 3 ∧ 3 ≤ 8 - 2 ∧
      (2 : ℝ) ^ (2 * 8 - 1) *
          stdNormalCDF (Real.sqrt (8 / (8 : ℝ)) * ((3 : ℝ) - (criticalM 8 : ℝ) + 1 / 2)) <
        (evenBinomPartialSum 8 3 : ℝ) := by
  have hmc : criticalM 8 = 3 := by rw [criticalM_eq_div_sub_one]
  have hsum : evenBinomPartialSum 8 3 = 22698 := by
    rw [evenBinomPartialSum_eq_sum]
    decide
  refine ⟨by omega, by omega, ?_⟩
  rw [hsum, hmc, stdNormalCDF_eq_cdf]
  have harg : Real.sqrt (8 / (8 : ℝ)) * ((3 : ℝ) - ((3 : ℕ) : ℝ) + 1 / 2) = 1 / 2 := by
    norm_num
  rw [harg]
  have hcdf_eq : cdf (gaussianReal 0 1) (1 / 2) =
      1 / 2 + ∫ t in (0 : ℝ)..(1 / 2 : ℝ), gaussianPDFReal 0 1 t := by
    have hint := TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (v := 1) 0 (1 / 2)
    have h0 := TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero 0
    have h1 := TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero (1 / 2)
    have hself := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
    linarith
  rw [hcdf_eq]
  have hpdf_le : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2 : ℝ),
      gaussianPDFReal 0 1 t ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (1 - t ^ 2 / 2 + t ^ 4 / 8) := by
    intro t _
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hsq : 0 ≤ t ^ 2 / 2 := by positivity
    have hexp : Real.exp (-(t ^ 2) / 2) ≤ 1 - t ^ 2 / 2 + t ^ 4 / 8 := by
      have h := exp_neg_le_quadratic hsq
      rw [show -(t ^ 2) / 2 = -(t ^ 2 / 2) by ring]
      linarith [show (t ^ 2 / 2) ^ 2 / 2 = t ^ 4 / 8 by ring]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hint_le : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), gaussianPDFReal 0 1 t ≤
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        (Real.sqrt (2 * Real.pi))⁻¹ * (1 - t ^ 2 / 2 + t ^ 4 / 8) := by
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun t ht ↦ hpdf_le t ?_
    · have hcont : Continuous (gaussianPDFReal 0 1) := by
        rw [gaussianPDFReal_def]
        fun_prop
      exact hcont.intervalIntegrable 0 (1 / 2)
    · exact (by fun_prop : Continuous fun t : ℝ ↦
        (Real.sqrt (2 * Real.pi))⁻¹ * (1 - t ^ 2 / 2 + t ^ 4 / 8)).intervalIntegrable 0 (1 / 2)
    · rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hpoly_int : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - t ^ 2 / 2 + t ^ 4 / 8) = 1843 / 3840 := by
    let F : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 40
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2 : ℝ),
        HasDerivAt F (1 - t ^ 2 / 2 + t ^ 4 / 8) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (t ^ 2 / 2) t := by
        have hp := (hasDerivAt_pow 3 t).div_const 6
        convert hp using 1
        ring
      have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 5 / 40) (t ^ 4 / 8) t := by
        have hp := (hasDerivAt_pow 5 t).div_const 40
        convert hp using 1
        ring
      exact (h1.fun_sub h2).fun_add h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2 / 2 + t ^ 4 / 8).intervalIntegrable _ _)]
    norm_num [F]
  rw [intervalIntegral.integral_const_mul, hpoly_int] at hint_le
  have hsqrt_gt : (2.5065 : ℝ) < Real.sqrt (2 * Real.pi) := by
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hinv_lt : (Real.sqrt (2 * Real.pi))⁻¹ < (2.5065 : ℝ)⁻¹ :=
    inv_strictAnti₀ (by norm_num) hsqrt_gt
  have hbound : (Real.sqrt (2 * Real.pi))⁻¹ * (1843 / 3840 : ℝ) <
      (2.5065 : ℝ)⁻¹ * (1843 / 3840 : ℝ) :=
    mul_lt_mul_of_pos_right hinv_lt (by norm_num)
  norm_num at hbound ⊢
  linarith

/-! ### Appendix Theorem 8: Sharp uniform CLT repair (`main.tex:805-823`) -/

private noncomputable def rademacherCoin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure rademacherCoin := by
  refine ⟨?_⟩
  simp [rademacherCoin, ENNReal.inv_two_add_inv_two]

private lemma rademacherCoin_singleton (b : Bool) : rademacherCoin {b} = 1 / 2 := by
  cases b <;> simp [rademacherCoin]

private def rademacherVal (b : Bool) : ℝ :=
  if b then 1 else -1

private noncomputable def rademacherProb : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ rademacherCoin)

private instance : IsProbabilityMeasure rademacherProb := by
  dsimp only [rademacherProb]
  infer_instance

private lemma rademacher_integral (f : Bool → ℝ) :
    ∫ b, f b ∂rademacherCoin = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have hfin_t : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    ⟨by simp⟩
  have hfin_f : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    ⟨by simp⟩
  have hint_t : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    @Integrable.of_finite _ _ _ _ _ _ _ hfin_t _
  have hint_f : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    @Integrable.of_finite _ _ _ _ _ _ _ hfin_f _
  rw [rademacherCoin, integral_add_measure hint_t hint_f, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp

private lemma rademacher_mean_zero :
    ∫ ω, rademacherVal (ω 0) ∂rademacherProb = 0 := by
  have hmap : rademacherProb.map (fun ω : ℕ → Bool ↦ ω 0) = rademacherCoin :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ rademacherCoin) 0
  have h1 : ∫ ω, rademacherVal (ω 0) ∂rademacherProb =
      ∫ b, rademacherVal b ∂(rademacherProb.map (fun ω : ℕ → Bool ↦ ω 0)) := by
    rw [integral_map (measurable_pi_apply 0).aemeasurable
      (measurable_of_finite rademacherVal).aestronglyMeasurable]
  rw [h1, hmap, rademacher_integral]
  norm_num [rademacherVal]

private lemma rademacher_second_moment_one :
    ∫ ω, (rademacherVal (ω 0)) ^ 2 ∂rademacherProb = 1 := by
  have hmap : rademacherProb.map (fun ω : ℕ → Bool ↦ ω 0) = rademacherCoin :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ rademacherCoin) 0
  have h1 : ∫ ω, (rademacherVal (ω 0)) ^ 2 ∂rademacherProb =
      ∫ b, (rademacherVal b) ^ 2 ∂(rademacherProb.map (fun ω : ℕ → Bool ↦ ω 0)) := by
    rw [integral_map (measurable_pi_apply 0).aemeasurable
      (measurable_of_finite (fun b ↦ (rademacherVal b) ^ 2)).aestronglyMeasurable]
  rw [h1, hmap, rademacher_integral]
  norm_num [rademacherVal]

private noncomputable def rademacherBinomCDF (N : ℕ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ N *
    ∑ r ∈ (Finset.range (N + 1)).filter
      (fun r : ℕ ↦ (2 * (r : ℝ) - (N : ℝ)) / Real.sqrt (N : ℝ) ≤ x),
      ((N.choose r : ℕ) : ℝ)

private lemma rademacherBinomCDF_eq_cdf_map (N : ℕ) (x : ℝ) :
    rademacherBinomCDF N x =
      cdf (rademacherProb.map
        (fun ω : ℕ → Bool ↦ (Real.sqrt (N : ℝ))⁻¹ *
          ∑ k ∈ Finset.range N, rademacherVal (ω k))) x := by
  let S : (ℕ → Bool) → ℝ := fun ω ↦
    (Real.sqrt (N : ℝ))⁻¹ * ∑ k ∈ Finset.range N, rademacherVal (ω k)
  have hS_meas : Measurable S := by
    refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ?_)
    exact (measurable_of_finite rademacherVal).comp (measurable_pi_apply k)
  have hprob : IsProbabilityMeasure (rademacherProb.map S) :=
    ⟨by rw [Measure.map_apply hS_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [cdf_eq_real, Measure.real, Measure.map_apply hS_meas measurableSet_Iic]
  let cyl (v : Fin N → Bool) : Set (ℕ → Bool) :=
    Set.pi (↑(Finset.range N)) (fun k ↦ if hk : k < N then {v ⟨k, hk⟩} else Set.univ)
  let good : Finset (Fin N → Bool) :=
    Finset.univ.filter fun v ↦
      (Real.sqrt (N : ℝ))⁻¹ * (∑ k : Fin N, rademacherVal (v k)) ≤ x
  have hpre : S ⁻¹' Set.Iic x = ⋃ v ∈ good, cyl v := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, exists_prop, good,
      Finset.mem_filter, Finset.mem_univ, true_and, cyl, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range]
    constructor
    · intro hω
      refine ⟨fun k : Fin N ↦ ω k.1, ?_, ?_⟩
      · have hsum_eq : ∑ k : Fin N, rademacherVal (ω k.1) =
            ∑ k ∈ Finset.range N, rademacherVal (ω k) := by
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ rademacherVal (ω k)) N]
        simpa [S, hsum_eq] using hω
      · intro k hk
        simp [hk]
    · rintro ⟨v, hv, hcyl⟩
      have hsum_eq : ∑ k ∈ Finset.range N, rademacherVal (ω k) =
          ∑ k : Fin N, rademacherVal (v k) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦ rademacherVal (ω k)) N]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h := hcyl k.1 k.2
        simp only [k.2, ↓reduceDIte, Set.mem_singleton_iff] at h
        rw [h]
      simpa [S, hsum_eq] using hv
  have hdisj : Set.PairwiseDisjoint (↑good : Set (Fin N → Bool)) cyl := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne
    ext k
    have hk1 := h1 k.1 (Finset.mem_range.mpr k.2)
    have hk2 := h2 k.1 (Finset.mem_range.mpr k.2)
    simp only [k.2, ↓reduceDIte, Set.mem_singleton_iff] at hk1 hk2
    exact hk1.symm.trans hk2
  have hcyl_meas : ∀ v : Fin N → Bool, MeasurableSet (cyl v) := fun v ↦
    MeasurableSet.pi (Finset.countable_toSet _) fun k _ ↦ by
      split_ifs <;> exact MeasurableSet.of_discrete
  have hcyl_val : ∀ v : Fin N → Bool, rademacherProb (cyl v) = (1 / 2 : ℝ≥0∞) ^ N := by
    intro v
    dsimp only [rademacherProb, cyl]
    rw [Measure.infinitePi_pi (μ := fun _ : ℕ ↦ rademacherCoin)
      (fun k _ ↦ by split_ifs <;> exact MeasurableSet.of_discrete)]
    calc
      ∏ k ∈ Finset.range N, rademacherCoin (if hk : k < N then {v ⟨k, hk⟩} else Set.univ)
        = ∏ k ∈ Finset.range N, (1 / 2 : ℝ≥0∞) := by
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          have hk' : k < N := Finset.mem_range.mp hk
          simp only [hk', ↓reduceDIte, rademacherCoin_singleton]
      _ = (1 / 2 : ℝ≥0∞) ^ N := by simp
  rw [hpre, measure_biUnion_finset hdisj (fun v _ ↦ hcyl_meas v)]
  simp_rw [hcyl_val, Finset.sum_const, nsmul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hrad_sum : ∀ v : Fin N → Bool,
      ∑ k : Fin N, rademacherVal (v k) =
        2 * ((Finset.univ.filter (fun k : Fin N ↦ v k = true)).card : ℝ) - (N : ℝ) := by
    intro v
    let T := Finset.univ.filter (fun k : Fin N ↦ v k = true)
    have hsplit : ∑ k : Fin N, rademacherVal (v k) =
        ∑ k ∈ T, rademacherVal (v k) + ∑ k ∈ Finset.univ \ T, rademacherVal (v k) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset
        (Finset.subset_univ T)]
    have h1 : ∑ k ∈ T, rademacherVal (v k) = (T.card : ℝ) := by
      have : ∀ k ∈ T, rademacherVal (v k) = 1 := fun k hk ↦ by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp [rademacherVal, hk]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ k ∈ Finset.univ \ T, rademacherVal (v k) = -((N - T.card : ℕ) : ℝ) := by
      have : ∀ k ∈ Finset.univ \ T, rademacherVal (v k) = -1 := fun k hk ↦ by
        simp only [T, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        cases hvk : v k
        · simp [rademacherVal]
        · exact (hk hvk).elim
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff,
        Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      ring
    have hTle : T.card ≤ N := by
      simpa [Fintype.card_fin] using Finset.card_le_univ T
    rw [hsplit, h1, h2, Nat.cast_sub hTle]
    ring
  have hcard_good_nat : good.card =
      ∑ r ∈ (Finset.range (N + 1)).filter
        (fun r : ℕ ↦ (2 * (r : ℝ) - (N : ℝ)) / Real.sqrt (N : ℝ) ≤ x),
        N.choose r := by
    let cnt (v : Fin N → Bool) : ℕ := (Finset.univ.filter (fun k : Fin N ↦ v k = true)).card
    have hgood_fib : good.card =
        ∑ r ∈ (Finset.range (N + 1)).filter
          (fun r : ℕ ↦ (2 * (r : ℝ) - (N : ℝ)) / Real.sqrt (N : ℝ) ≤ x),
          (good.filter (fun v ↦ cnt v = r)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, good, Finset.mem_univ,
          true_and]
        constructor
        · intro hv
          refine ⟨cnt v, ⟨?_, ?_⟩, hv, rfl⟩
          · have hle : cnt v ≤ N := by
              simpa [cnt, Fintype.card_fin] using
                Finset.card_le_univ (Finset.univ.filter (fun k : Fin N ↦ v k = true))
            omega
          · rw [div_eq_inv_mul, ← hrad_sum v]
            exact hv
        · rintro ⟨r, _, hv, _⟩
          exact hv
      · intro r₁ _ r₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro v h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [hgood_fib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    have hfib_eq : good.filter (fun v ↦ cnt v = r) =
        Finset.univ.filter (fun v : Fin N → Bool ↦ cnt v = r) := by
      ext v
      simp only [Finset.mem_filter, good, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hcnt
      rw [hrad_sum v, ← div_eq_inv_mul]
      simpa [cnt, hcnt] using hr.2
    rw [hfib_eq]
    have hbij : (Finset.univ.filter (fun v : Fin N → Bool ↦ cnt v = r)).card =
        ((Finset.univ : Finset (Fin N)).powersetCard r).card := by
      refine Finset.card_bij (fun v _ ↦ Finset.univ.filter (fun k : Fin N ↦ v k = true))
        ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, cnt] at hv
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hv⟩
      · intro v₁ _ v₂ _ heq
        ext k
        have hk : k ∈ Finset.univ.filter (fun j : Fin N ↦ v₁ j = true) ↔
            k ∈ Finset.univ.filter (fun j : Fin N ↦ v₂ j = true) := by
          rw [heq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        cases hv1 : v₁ k <;> cases hv2 : v₂ k <;> simp_all
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        refine ⟨fun k ↦ decide (k ∈ S), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, cnt, decide_eq_true_eq]
          have : Finset.univ.filter (fun k : Fin N ↦ k ∈ S) = S := by
            ext k; simp
          rw [this, hS.2]
        · ext k; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcard_good : (good.card : ℝ) =
      ∑ r ∈ (Finset.range (N + 1)).filter
        (fun r : ℕ ↦ (2 * (r : ℝ) - (N : ℝ)) / Real.sqrt (N : ℝ) ≤ x),
        ((N.choose r : ℕ) : ℝ) := by
    exact_mod_cast hcard_good_nat
  rw [rademacherBinomCDF, ← hcard_good, mul_comm]

private lemma tendsto_rademacherBinomCDF (x : ℝ) :
    Tendsto (fun N : ℕ ↦ rademacherBinomCDF N x) atTop (𝓝 (stdNormalCDF x)) := by
  have hindep : iIndepFun (fun (k : ℕ) (ω : ℕ → Bool) ↦ rademacherVal (ω k)) rademacherProb :=
    ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_of_finite rademacherVal)
  have hident : ∀ i : ℕ, IdentDistrib (fun ω : ℕ → Bool ↦ rademacherVal (ω i))
      (fun ω : ℕ → Bool ↦ rademacherVal (ω 0)) rademacherProb rademacherProb := by
    intro i
    refine ⟨((measurable_of_finite rademacherVal).comp (measurable_pi_apply i)).aemeasurable,
      ((measurable_of_finite rademacherVal).comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    change rademacherProb.map (rademacherVal ∘ fun ω : ℕ → Bool ↦ ω i) =
      rademacherProb.map (rademacherVal ∘ fun ω : ℕ → Bool ↦ ω 0)
    rw [← Measure.map_map (measurable_of_finite rademacherVal) (measurable_pi_apply i),
      ← Measure.map_map (measurable_of_finite rademacherVal) (measurable_pi_apply 0)]
    dsimp only [rademacherProb]
    rw [Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ rademacherCoin) i,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ rademacherCoin) 0]
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum
    (X := fun k ω ↦ rademacherVal (ω k))
    (Y := id) (P := rademacherProb) (P' := gaussianReal 0 1)
    HasLaw.id rademacher_mean_zero rademacher_second_moment_one hindep hident
  have hcont : ContinuousAt (cdf ((gaussianReal 0 1).map id)) x := by
    rw [Measure.map_id]
    exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have hcdf := hclt.tendsto_cdf_of_continuousAt hcont
  rw [Measure.map_id, ← stdNormalCDF_eq_cdf] at hcdf
  refine hcdf.congr' ?_
  filter_upwards with N
  exact (rademacherBinomCDF_eq_cdf_map N x).symm

private lemma monotone_rademacherBinomCDF (N : ℕ) : Monotone (rademacherBinomCDF N) := by
  intro x y hxy
  dsimp only [rademacherBinomCDF]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
  intro r hr
  simp only [Finset.mem_filter] at hr ⊢
  exact ⟨hr.1, hr.2.trans hxy⟩

private lemma rademacherBinomCDF_nonneg (N : ℕ) (x : ℝ) : 0 ≤ rademacherBinomCDF N x := by
  dsimp only [rademacherBinomCDF]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)

private lemma rademacherBinomCDF_le_one (N : ℕ) (x : ℝ) : rademacherBinomCDF N x ≤ 1 := by
  dsimp only [rademacherBinomCDF]
  have hle : ∑ r ∈ (Finset.range (N + 1)).filter
      (fun r : ℕ ↦ (2 * (r : ℝ) - (N : ℝ)) / Real.sqrt (N : ℝ) ≤ x),
      ((N.choose r : ℕ) : ℝ) ≤ ∑ r ∈ Finset.range (N + 1), ((N.choose r : ℕ) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
  have hsum : ∑ r ∈ Finset.range (N + 1), ((N.choose r : ℕ) : ℝ) = (2 : ℝ) ^ N := by
    exact_mod_cast Nat.sum_range_choose N
  calc
    (1 / 2 : ℝ) ^ N * _ ≤ (1 / 2 : ℝ) ^ N * (2 : ℝ) ^ N :=
      mul_le_mul_of_nonneg_left (hsum ▸ hle) (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

private lemma stdNormalCDF_lip (a b : ℝ) : |stdNormalCDF b - stdNormalCDF a| ≤ |b - a| := by
  have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖gaussianPDFReal 0 1 t‖ ≤ 1 := by
    intro t _
    rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 t), gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hexp : Real.exp (-(t ^ 2) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (Real.sqrt_pos.mpr (by positivity))]
      have hpi := Real.pi_gt_three
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)
        ≤ 1 * 1 := mul_le_mul hinv hexp (Real.exp_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t ↦ cdf (gaussianReal 0 1) t) (f' := gaussianPDFReal 0 1) (s := Set.univ) (C := 1)
    (fun t _ ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).hasDerivWithinAt)
    hbound convex_univ (Set.mem_univ a) (Set.mem_univ b)
  simpa [stdNormalCDF_eq_cdf, Real.norm_eq_abs] using h

/-- Pólya's uniform convergence theorem specialized to `rademacherBinomCDF` and `stdNormalCDF`. -/
private lemma tendsto_uniform_rademacherBinomCDF :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : ℝ,
      |rademacherBinomCDF N x - stdNormalCDF x| < ε := by
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  have hfun : stdNormalCDF = fun t ↦ cdf (gaussianReal 0 1) t := funext stdNormalCDF_eq_cdf
  have hbot : Tendsto stdNormalCDF atBot (𝓝 0) := by
    rw [hfun]; exact ProbabilityTheory.tendsto_cdf_atBot (gaussianReal 0 1)
  have htop : Tendsto stdNormalCDF atTop (𝓝 1) := by
    rw [hfun]; exact ProbabilityTheory.tendsto_cdf_atTop (gaussianReal 0 1)
  obtain ⟨A, hA⟩ := Filter.eventually_atBot.mp (hbot.eventually (gt_mem_nhds hε4))
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
    (htop.eventually (lt_mem_nhds (show 1 - ε / 4 < 1 by linarith)))
  let M : ℝ := max (max (-A) B) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_neg : stdNormalCDF (-M) < ε / 4 := by
    have hle : -M ≤ A := by
      have : -A ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    exact hA (-M) hle
  have hM_pos_tail : 1 - stdNormalCDF M < ε / 4 := by
    have hle : B ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith [hB M hle]
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * M / (ε / 4))
  let K' : ℕ := max K 1
  have hK'_pos : (0 : ℝ) < (K' : ℝ) := by exact_mod_cast (show 0 < K' by omega)
  have hstep_lt : 2 * M / (K' : ℝ) < ε / 4 := by
    have hKle : (K : ℝ) ≤ (K' : ℝ) := by exact_mod_cast le_max_left K 1
    have hlt : 2 * M / (ε / 4) < (K' : ℝ) := lt_of_lt_of_le hK hKle
    rw [div_lt_iff₀ hε4] at hlt
    rw [div_lt_iff₀ hK'_pos]
    linarith
  let grid (i : ℕ) : ℝ := -M + (i : ℝ) * (2 * M / (K' : ℝ))
  have hgrid_0 : grid 0 = -M := by simp [grid]
  have hgrid_K : grid K' = M := by
    simp only [grid]
    field_simp [hK'_pos.ne']
    ring
  have hfin : ∀ i ∈ Finset.range (K' + 1),
      ∃ Ni : ℕ, ∀ N ≥ Ni, |rademacherBinomCDF N (grid i) - stdNormalCDF (grid i)| < ε / 4 := by
    intro i _
    have hlim := tendsto_rademacherBinomCDF (grid i)
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨Ni, hNi⟩ := hlim (ε / 4) hε4
    exact ⟨Ni, fun N hN ↦ by simpa [Real.dist_eq] using hNi N hN⟩
  choose Ngrid hNgrid using hfin
  let N₀ : ℕ := (Finset.range (K' + 1)).sup
    (fun i ↦ if hi : i ∈ Finset.range (K' + 1) then Ngrid i hi else 0)
  refine ⟨N₀, fun N hN x ↦ ?_⟩
  have hgrid_close : ∀ i (hi : i ≤ K'),
      |rademacherBinomCDF N (grid i) - stdNormalCDF (grid i)| < ε / 4 := by
    intro i hi
    have hmem : i ∈ Finset.range (K' + 1) := Finset.mem_range.mpr (by omega)
    have hNi_le : Ngrid i hmem ≤ N₀ := by
      have h := Finset.le_sup
        (f := fun j ↦ if hj : j ∈ Finset.range (K' + 1) then Ngrid j hj else 0) hmem
      split_ifs at h
      exact h
    exact hNgrid i hmem N (le_trans hNi_le hN)
  have hΦ_mono : Monotone stdNormalCDF := by
    rw [hfun]; exact ProbabilityTheory.monotone_cdf _
  have hΦ_nonneg : ∀ t, 0 ≤ stdNormalCDF t := fun t ↦ by
    rw [stdNormalCDF_eq_cdf]; exact ProbabilityTheory.cdf_nonneg _ _
  have hΦ_le_one : ∀ t, stdNormalCDF t ≤ 1 := fun t ↦ by
    rw [stdNormalCDF_eq_cdf]; exact ProbabilityTheory.cdf_le_one _ _
  by_cases hxL : x ≤ -M
  · have hF_le : rademacherBinomCDF N x ≤ rademacherBinomCDF N (-M) :=
      monotone_rademacherBinomCDF N hxL
    have hF0 := hgrid_close 0 (Nat.zero_le _)
    rw [hgrid_0] at hF0
    have hF_nonneg := rademacherBinomCDF_nonneg N x
    have hΦ_le : stdNormalCDF x ≤ stdNormalCDF (-M) := hΦ_mono hxL
    have hΦ_nn := hΦ_nonneg x
    rw [abs_lt] at hF0 ⊢
    constructor <;> linarith
  · push Not at hxL
    by_cases hxR : M ≤ x
    · have hF_ge : rademacherBinomCDF N M ≤ rademacherBinomCDF N x :=
        monotone_rademacherBinomCDF N hxR
      have hFK := hgrid_close K' le_rfl
      rw [hgrid_K] at hFK
      have hF_le1 := rademacherBinomCDF_le_one N x
      have hΦ_ge : stdNormalCDF M ≤ stdNormalCDF x := hΦ_mono hxR
      have hΦ_le1 := hΦ_le_one x
      rw [abs_lt] at hFK ⊢
      constructor <;> linarith
    · push Not at hxR
      let i : ℕ := Nat.floor ((x + M) / (2 * M / (K' : ℝ)))
      have hstep_pos : 0 < 2 * M / (K' : ℝ) := by positivity
      have hi_nonneg : 0 ≤ (x + M) / (2 * M / (K' : ℝ)) :=
        div_nonneg (by linarith) hstep_pos.le
      have hi_le_x : grid i ≤ x := by
        have hfl : (i : ℝ) ≤ (x + M) / (2 * M / (K' : ℝ)) := Nat.floor_le hi_nonneg
        have hmul := (le_div_iff₀ hstep_pos).mp hfl
        dsimp only [grid]
        linarith
      have hx_le_succ : x ≤ grid (i + 1) := by
        have hfl : (x + M) / (2 * M / (K' : ℝ)) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
        have hmul := (div_lt_iff₀ hstep_pos).mp hfl
        dsimp only [grid]
        push_cast
        linarith
      have hi_lt_K' : i < K' := by
        have hratio_lt : (x + M) / (2 * M / (K' : ℝ)) < (K' : ℝ) := by
          rw [div_lt_iff₀ hstep_pos]
          have : (K' : ℝ) * (2 * M / (K' : ℝ)) = 2 * M := mul_div_cancel₀ _ hK'_pos.ne'
          linarith
        exact (Nat.floor_lt hi_nonneg).mpr hratio_lt
      have hFi := hgrid_close i (by omega)
      have hFi1 := hgrid_close (i + 1) (by omega)
      have hΦ_step : stdNormalCDF (grid (i + 1)) - stdNormalCDF (grid i) < ε / 4 := by
        have hdiff : grid (i + 1) - grid i = 2 * M / (K' : ℝ) := by
          dsimp only [grid]; push_cast; ring
        have h1 := stdNormalCDF_lip (grid i) (grid (i + 1))
        rw [hdiff, abs_of_pos hstep_pos,
          abs_of_nonneg (sub_nonneg.mpr (hΦ_mono (by linarith)))] at h1
        linarith
      have hF_mono1 := monotone_rademacherBinomCDF N hi_le_x
      have hF_mono2 := monotone_rademacherBinomCDF N hx_le_succ
      have hΦ_mono1 := hΦ_mono hi_le_x
      have hΦ_mono2 := hΦ_mono hx_le_succ
      rw [abs_lt] at hFi hFi1 ⊢
      constructor <;> linarith

/-- **Sharp uniform CLT repair of Appendix Theorem 8** (`main.tex:805-823`):
as $n \to \infty$, the normalized even-binomial partial sum
$2^{-(2n-1)} \mathrm{evenBinomPartialSum}(n, m)$ converges **uniformly** over all
$m_c(n) \le m \le n - 2$ to the normal CDF $\Phi(\sqrt{8/n}(m - m_c(n) + 0.5))$. -/
theorem tendsto_uniform_evenBinomPartialSum_div_two_pow_sub_stdNormalCDF :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m : ℕ, criticalM n ≤ m → m ≤ n - 2 →
      |(evenBinomPartialSum n m : ℝ) / (2 : ℝ) ^ (2 * n - 1) -
        stdNormalCDF (Real.sqrt (8 / (n : ℝ)) *
          ((m : ℝ) - (criticalM n : ℝ) + 1 / 2))| < ε := by
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨M₁, hM₁⟩ := tendsto_uniform_rademacherBinomCDF (ε / 3) hε3
  have htail1 : Tendsto (fun n : ℕ ↦ (1 + ((2 * n).choose 2 : ℝ)) / (2 : ℝ) ^ (2 * n - 1))
      atTop (𝓝 0) := by
    have hpoly : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)
    have hbound : ∀ n : ℕ, 3 ≤ n →
        (1 + ((2 * n).choose 2 : ℝ)) / (2 : ℝ) ^ (2 * n - 1) ≤
          4 * (((n : ℝ) ^ 2) / (2 : ℝ) ^ n) := by
      intro n hn
      have hch : ((2 * n).choose 2 : ℝ) = (2 * (n : ℝ)) * (2 * (n : ℝ) - 1) / 2 := by
        rw [Nat.choose_two_right]
        have h2n1 : 1 ≤ 2 * n := by omega
        have heven : 2 ∣ 2 * n * (2 * n - 1) := dvd_mul_of_dvd_left ⟨n, rfl⟩ _
        rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub h2n1]
        push_cast
        ring
      have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * n - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hnum : 1 + ((2 * n).choose 2 : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
        rw [hch]
        have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      calc
        (1 + ((2 * n).choose 2 : ℝ)) / (2 : ℝ) ^ (2 * n - 1)
          ≤ (4 * (n : ℝ) ^ 2) / (2 : ℝ) ^ n :=
            div_le_div₀ (by positivity) hnum (by positivity) hpow
        _ = 4 * (((n : ℝ) ^ 2) / (2 : ℝ) ^ n) := by ring
    refine squeeze_zero' ?_ ?_ (by simpa using hpoly.const_mul 4)
    · filter_upwards with n; positivity
    · filter_upwards [eventually_ge_atTop 3] with n hn; exact hbound n hn
  have htail2 : Tendsto (fun n : ℕ ↦ 5 / Real.sqrt (2 * (n : ℝ))) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * (n : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.div_atTop hsqrt
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htail1) (ε / 3) hε3
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp htail2) (ε / 3) hε3
  refine ⟨max (max (max M₁ N₁) N₂) 3, fun n hn m hmlo hmhi ↦ ?_⟩
  have hnM1 : M₁ ≤ 2 * n - 1 := by omega
  have hnN1 : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hn)
  have hnN2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  let z : ℝ := (4 * (m : ℝ) + 5 - 2 * (n : ℝ)) / Real.sqrt ((2 * n - 1 : ℕ) : ℝ)
  let α : ℝ := Real.sqrt (8 / (n : ℝ)) * ((m : ℝ) - (criticalM n : ℝ) + 1 / 2)
  have hcdf_eq : rademacherBinomCDF (2 * n - 1) z =
      ((evenBinomPartialSum n m : ℝ) + 1 + ((2 * n).choose 2 : ℝ)) / (2 : ℝ) ^ (2 * n - 1) := by
    have hfilt : (Finset.range (2 * n - 1 + 1)).filter
        (fun r : ℕ ↦ (2 * (r : ℝ) - ((2 * n - 1 : ℕ) : ℝ)) /
          Real.sqrt ((2 * n - 1 : ℕ) : ℝ) ≤ z) =
        Finset.range (2 * m + 3) := by
      have hsq_pos : 0 < Real.sqrt ((2 * n - 1 : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < 2 * n - 1 by omega))
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, z]
      rw [div_le_div_iff_of_pos_right hsq_pos]
      have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
      rw [hcast]
      constructor
      · rintro ⟨_, hle⟩
        have hr_le : (r : ℝ) ≤ 2 * (m : ℝ) + 2 := by linarith
        have hr_nat : r ≤ 2 * m + 2 := by exact_mod_cast hr_le
        omega
      · intro hr
        refine ⟨by omega, ?_⟩
        have hr_le : (r : ℝ) ≤ 2 * (m : ℝ) + 2 := by
          exact_mod_cast (show r ≤ 2 * m + 2 by omega)
        linarith
    rw [rademacherBinomCDF, hfilt]
    have hpas := evenBinomPartialSum_add_eq_sum_choose_pred hn1 m
    have hpasR : ((evenBinomPartialSum n m : ℝ) + 1 + ((2 * n).choose 2 : ℝ)) =
        ∑ r ∈ Finset.range (2 * m + 3), (((2 * n - 1).choose r : ℕ) : ℝ) := by
      exact_mod_cast hpas
    rw [← hpasR, one_div, inv_pow, ← div_eq_inv_mul]
  have hza : |z - α| ≤ 5 / Real.sqrt (2 * (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    have h2n1_pos : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * n - 1 by omega)
    have hsq2n_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr h2n_pos
    have hsq2n1_pos : 0 < Real.sqrt ((2 * n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr h2n1_pos
    have hsqrt8 : Real.sqrt (8 / (n : ℝ)) = 4 / Real.sqrt (2 * (n : ℝ)) := by
      rw [eq_div_iff hsq2n_pos.ne', ← Real.sqrt_mul (by positivity)]
      have h16 : 8 / (n : ℝ) * (2 * (n : ℝ)) = 4 ^ 2 := by field_simp [hn_pos.ne']; ring
      rw [h16, Real.sqrt_sq (by norm_num)]
    have hα_eq : α = (4 * (m : ℝ) - 4 * (criticalM n : ℝ) + 2) / Real.sqrt (2 * (n : ℝ)) := by
      simp only [α, hsqrt8]; ring
    let d : ℝ := 4 * (m : ℝ) + 5 - 2 * (n : ℝ)
    have hd_abs : |d| ≤ 2 * (n : ℝ) := by
      have hm_hiN : m + 2 ≤ n := by omega
      have hm_hiR : (m : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hm_hiN
      have hm_loN : n ≤ 2 * m + 3 := by
        simp only [criticalM_eq_div_sub_one] at hmlo
        omega
      have hm_loR : (n : ℝ) ≤ 2 * (m : ℝ) + 3 := by exact_mod_cast hm_loN
      rw [abs_le]
      dsimp only [d]
      constructor <;> linarith
    have hpart1 : |d / Real.sqrt ((2 * n - 1 : ℕ) : ℝ) - d / Real.sqrt (2 * (n : ℝ))| ≤
        2 / Real.sqrt (2 * (n : ℝ)) := by
      have hcast2n1 : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
      have hdiff_sqrt :
          Real.sqrt (2 * (n : ℝ)) - Real.sqrt ((2 * n - 1 : ℕ) : ℝ) =
            1 / (Real.sqrt (2 * (n : ℝ)) + Real.sqrt ((2 * n - 1 : ℕ) : ℝ)) := by
        have hpos : 0 < Real.sqrt (2 * (n : ℝ)) + Real.sqrt ((2 * n - 1 : ℕ) : ℝ) := by positivity
        rw [eq_div_iff hpos.ne']
        have hsq : (Real.sqrt (2 * (n : ℝ)) - Real.sqrt ((2 * n - 1 : ℕ) : ℝ)) *
            (Real.sqrt (2 * (n : ℝ)) + Real.sqrt ((2 * n - 1 : ℕ) : ℝ)) =
            (Real.sqrt (2 * (n : ℝ))) ^ 2 - (Real.sqrt ((2 * n - 1 : ℕ) : ℝ)) ^ 2 := by ring
        rw [hsq, Real.sq_sqrt h2n_pos.le, Real.sq_sqrt h2n1_pos.le, hcast2n1]
        ring
      have hrew : d / Real.sqrt ((2 * n - 1 : ℕ) : ℝ) - d / Real.sqrt (2 * (n : ℝ)) =
          d * (Real.sqrt (2 * (n : ℝ)) - Real.sqrt ((2 * n - 1 : ℕ) : ℝ)) /
            (Real.sqrt ((2 * n - 1 : ℕ) : ℝ) * Real.sqrt (2 * (n : ℝ))) := by
        field_simp [hsq2n1_pos.ne', hsq2n_pos.ne']
      rw [hrew, hdiff_sqrt, abs_div, abs_mul, abs_of_pos (by positivity :
        0 < 1 / (Real.sqrt (2 * (n : ℝ)) + Real.sqrt ((2 * n - 1 : ℕ) : ℝ))),
        abs_of_pos (by positivity :
          0 < Real.sqrt ((2 * n - 1 : ℕ) : ℝ) * Real.sqrt (2 * (n : ℝ)))]
      have hden1 : (n : ℝ) ≤ Real.sqrt ((2 * n - 1 : ℕ) : ℝ) * Real.sqrt (2 * (n : ℝ)) := by
        rw [← Real.sqrt_mul h2n1_pos.le, Real.le_sqrt hn_pos.le (by positivity)]
        rw [hcast2n1]
        have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        nlinarith
      have hden2 : Real.sqrt (2 * (n : ℝ)) ≤
          Real.sqrt (2 * (n : ℝ)) + Real.sqrt ((2 * n - 1 : ℕ) : ℝ) := by linarith
      have hfrac : 1 / (Real.sqrt (2 * (n : ℝ)) + Real.sqrt ((2 * n - 1 : ℕ) : ℝ)) ≤
          1 / Real.sqrt (2 * (n : ℝ)) :=
        one_div_le_one_div_of_le hsq2n_pos hden2
      calc
        |d| * (1 / (Real.sqrt (2 * (n : ℝ)) + Real.sqrt ((2 * n - 1 : ℕ) : ℝ))) /
            (Real.sqrt ((2 * n - 1 : ℕ) : ℝ) * Real.sqrt (2 * (n : ℝ)))
          ≤ (2 * (n : ℝ)) * (1 / Real.sqrt (2 * (n : ℝ))) / (n : ℝ) := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul hd_abs hfrac (by positivity) (by positivity)) hn_pos hden1
        _ = 2 / Real.sqrt (2 * (n : ℝ)) := by field_simp [hn_pos.ne']
    have hpart2 : |d / Real.sqrt (2 * (n : ℝ)) - α| ≤ 3 / Real.sqrt (2 * (n : ℝ)) := by
      rw [hα_eq, ← sub_div, abs_div, abs_of_pos hsq2n_pos]
      refine div_le_div_of_nonneg_right ?_ hsq2n_pos.le
      have hmc_lo : 2 * n ≤ 4 * criticalM n + 6 := by
        simp only [criticalM_eq_div_sub_one]; omega
      have hmc_hi : 4 * criticalM n + 4 ≤ 2 * n := by
        simp only [criticalM_eq_div_sub_one]; omega
      have hmc_loR : 2 * (n : ℝ) ≤ 4 * (criticalM n : ℝ) + 6 := by exact_mod_cast hmc_lo
      have hmc_hiR : 4 * (criticalM n : ℝ) + 4 ≤ 2 * (n : ℝ) := by exact_mod_cast hmc_hi
      rw [abs_le]
      dsimp only [d]
      constructor <;> linarith
    have htri := abs_sub_le z (d / Real.sqrt (2 * (n : ℝ))) α
    have hz_eq : z = d / Real.sqrt ((2 * n - 1 : ℕ) : ℝ) := rfl
    rw [← hz_eq] at hpart1
    have h23 : 2 / Real.sqrt (2 * (n : ℝ)) + 3 / Real.sqrt (2 * (n : ℝ)) =
        5 / Real.sqrt (2 * (n : ℝ)) := by ring
    linarith
  have h1 : |(evenBinomPartialSum n m : ℝ) / (2 : ℝ) ^ (2 * n - 1) -
      rademacherBinomCDF (2 * n - 1) z| < ε / 3 := by
    rw [hcdf_eq]
    have hsub : (evenBinomPartialSum n m : ℝ) / (2 : ℝ) ^ (2 * n - 1) -
        ((evenBinomPartialSum n m : ℝ) + 1 + ((2 * n).choose 2 : ℝ)) / (2 : ℝ) ^ (2 * n - 1) =
        -((1 + ((2 * n).choose 2 : ℝ)) / (2 : ℝ) ^ (2 * n - 1)) := by ring
    rw [hsub, abs_neg]
    have hdist := hN₁ n hnN1
    rwa [Real.dist_eq, sub_zero] at hdist
  have h2 : |rademacherBinomCDF (2 * n - 1) z - stdNormalCDF z| < ε / 3 :=
    hM₁ (2 * n - 1) hnM1 z
  have h3 : |stdNormalCDF z - stdNormalCDF α| < ε / 3 := by
    have hlip := stdNormalCDF_lip α z
    have hdist := hN₂ n hnN2
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hdist
    exact lt_of_le_of_lt (le_trans hlip hza) hdist
  have htri1 := abs_sub_le ((evenBinomPartialSum n m : ℝ) / (2 : ℝ) ^ (2 * n - 1))
    (rademacherBinomCDF (2 * n - 1) z) (stdNormalCDF α)
  have htri2 := abs_sub_le (rademacherBinomCDF (2 * n - 1) z) (stdNormalCDF z) (stdNormalCDF α)
  linarith

/-- Sequential corollary of `tendsto_uniform_evenBinomPartialSum_div_two_pow_sub_stdNormalCDF`:
along any sequence $m(n)$ eventually satisfying $m_c(n) \le m(n) \le n - 2$,
$2^{-(2n-1)} \mathrm{evenBinomPartialSum}(n, m(n))$ converges to
$\Phi(\sqrt{8/n}(m(n) - m_c(n) + 0.5))$. -/
theorem tendsto_evenBinomPartialSum_div_two_pow_sub_stdNormalCDF
    (m : ℕ → ℕ) (hm : ∀ᶠ n in atTop, criticalM n ≤ m n ∧ m n ≤ n - 2) :
    Tendsto (fun n : ℕ ↦ (evenBinomPartialSum n (m n) : ℝ) / (2 : ℝ) ^ (2 * n - 1) -
      stdNormalCDF (Real.sqrt (8 / (n : ℝ)) *
        ((m n : ℝ) - (criticalM n : ℝ) + 1 / 2))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := tendsto_uniform_evenBinomPartialSum_div_two_pow_sub_stdNormalCDF ε hε
  rw [Filter.eventually_atTop] at hm
  obtain ⟨N₁, hN₁⟩ := hm
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  have ⟨hlo, hhi⟩ := hN₁ n (le_trans (le_max_right _ _) hn)
  simpa [Real.dist_eq, sub_zero] using hN₀ n (le_trans (le_max_left _ _) hn) (m n) hlo hhi

/-! ### Section 4.2 Corollary 3 (`main.tex:719-721`) -/

/-- Exact logarithmic exponent identity:
$2^{2n-1} \Phi(x) = 2^{2n - 1 + \log_2(\Phi(x))}$ for all $n \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem two_pow_mul_stdNormalCDF_eq (n : ℕ) (x : ℝ) :
    (2 : ℝ) ^ (2 * n - 1) * stdNormalCDF x =
      (2 : ℝ) ^ (((2 * n - 1 : ℕ) : ℝ) + Real.logb 2 (stdNormalCDF x)) := by
  have hpos : 0 < stdNormalCDF x := by
    rw [stdNormalCDF_eq_cdf]
    exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
    Real.rpow_logb (by norm_num) (by norm_num) hpos]

/-- Sign witness for `main.tex:720`: the literal formula $2^{2n-1 - \log_2(\Phi(x))}$
disagrees with $2^{2n-1} \Phi(x)$ because $\log_2(\Phi(x)) < 0$ (e.g. at $n = 2, x = 0$,
$2^3 \Phi(0) = 4 \neq 16 = 2^{3 - \log_2(\Phi(0))}$). -/
theorem not_two_pow_mul_stdNormalCDF_eq_sub_logb :
    (2 : ℝ) ^ (2 * 2 - 1) * stdNormalCDF 0 ≠
      (2 : ℝ) ^ (((2 * 2 - 1 : ℕ) : ℝ) - Real.logb 2 (stdNormalCDF 0)) := by
  have h0 : stdNormalCDF 0 = 1 / 2 := by
    rw [stdNormalCDF_eq_cdf]
    exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  rw [h0]
  have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlog]
  norm_num

/-- **Corollary 3 (sharp asymptotic equivalence)** (`main.tex:719-721`): for any fixed $N > 0$
and any sequence $m(n)$ eventually satisfying $m_c(n) \le m(n) \le n - 2$,
$$\chi_t^{(general)}(N, n, m(n)) \sim_{n \to \infty} N \cdot 2^{2n - 1 + \log_2(\Phi(\alpha_n))},$$
where $\alpha_n = \sqrt{\frac{8}{n}}(m(n) - m_c(n) + 0.5)$. -/
theorem chiGeneral_isEquivalent_exp {N : ℝ} (hN : 0 < N) (m : ℕ → ℕ)
    (hm : ∀ᶠ n in atTop, criticalM n ≤ m n ∧ m n ≤ n - 2) :
    (fun n : ℕ ↦ chiGeneral N n (m n)) ~[atTop]
      (fun n : ℕ ↦
        N * (2 : ℝ) ^ (((2 * n - 1 : ℕ) : ℝ) +
          Real.logb 2 (stdNormalCDF (Real.sqrt (8 / (n : ℝ)) *
            ((m n : ℝ) - (criticalM n : ℝ) + 1 / 2))))) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim := tendsto_evenBinomPartialSum_div_two_pow_sub_stdNormalCDF m hm
    have hdiv0 : Tendsto (fun n : ℕ ↦
        ((evenBinomPartialSum n (m n) : ℝ) / (2 : ℝ) ^ (2 * n - 1) -
          stdNormalCDF (Real.sqrt (8 / (n : ℝ)) *
            ((m n : ℝ) - (criticalM n : ℝ) + 1 / 2))) /
        stdNormalCDF (Real.sqrt (8 / (n : ℝ)) *
          ((m n : ℝ) - (criticalM n : ℝ) + 1 / 2))) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop] at hlim ⊢
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hlim (ε / 2) (by linarith)
      rw [Filter.eventually_atTop] at hm
      obtain ⟨N₁, hN₁⟩ := hm
      refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
      set α : ℝ := Real.sqrt (8 / (n : ℝ)) * ((m n : ℝ) - (criticalM n : ℝ) + 1 / 2)
      have hge : criticalM n ≤ m n := (hN₁ n (le_trans (le_max_right _ _) hn)).1
      have harg_nn : 0 ≤ α := by
        have h1 : (criticalM n : ℝ) ≤ (m n : ℝ) := by exact_mod_cast hge
        exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
      have hΦ_ge : (1 / 2 : ℝ) ≤ stdNormalCDF α := by
        rw [stdNormalCDF_eq_cdf]
        have hle := ProbabilityTheory.monotone_cdf (gaussianReal 0 1) harg_nn
        rwa [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hle
      have hnum := hN₀ n (le_trans (le_max_left _ _) hn)
      rw [Real.dist_eq, sub_zero] at hnum ⊢
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < stdNormalCDF α)]
      have hle : |((evenBinomPartialSum n (m n) : ℝ) / (2 : ℝ) ^ (2 * n - 1) - stdNormalCDF α)| /
          stdNormalCDF α ≤
          |((evenBinomPartialSum n (m n) : ℝ) / (2 : ℝ) ^ (2 * n - 1) - stdNormalCDF α)| /
            (1 / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hΦ_ge
      linarith
    have h1 := hdiv0.add_const (1 : ℝ)
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _hn
    dsimp only [Pi.div_apply]
    set α : ℝ := Real.sqrt (8 / (n : ℝ)) * ((m n : ℝ) - (criticalM n : ℝ) + 1 / 2)
    rw [← two_pow_mul_stdNormalCDF_eq n α, chiGeneral_eq_mul_sum]
    have hΦ_ne : stdNormalCDF α ≠ 0 := by
      rw [stdNormalCDF_eq_cdf]
      exact (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero α).ne'
    have h2_ne : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := by positivity
    field_simp [hN.ne', hΦ_ne, h2_ne]
    ring
  · filter_upwards [eventually_ge_atTop 1] with n _hn
    rw [← two_pow_mul_stdNormalCDF_eq n]
    have hΦ_pos : 0 < stdNormalCDF (Real.sqrt (8 / (n : ℝ)) *
        ((m n : ℝ) - (criticalM n : ℝ) + 1 / 2)) := by
      rw [stdNormalCDF_eq_cdf]
      exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n - 1) := by positivity
    exact mul_ne_zero hN.ne' (mul_ne_zero h2_pos.ne' hΦ_pos.ne')

/-- **Corollary 3 (`+ log_2` exponent)** (`main.tex:719-721`): for any nonnegative gate count
$N(n)$ and any sequence $m(n)$ eventually satisfying $m_c(n) \le m(n)$,
$\chi_t^{(general)}(N(n), n, m(n)) = \mathcal{O}(N(n) 2^{2n - 1 + \log_2(\Phi(\alpha_n))})$. -/
theorem chiGeneral_isBigO_exp {N : ℕ → ℝ} (hN : ∀ n, 0 ≤ N n) (m : ℕ → ℕ)
    (hm : ∀ᶠ n in atTop, criticalM n ≤ m n) :
    (fun n : ℕ ↦ chiGeneral (N n) n (m n)) =O[atTop]
      (fun n : ℕ ↦
        N n * (2 : ℝ) ^ (((2 * n - 1 : ℕ) : ℝ) +
          Real.logb 2 (stdNormalCDF (Real.sqrt (8 / (n : ℝ)) *
            ((m n : ℝ) - (criticalM n : ℝ) + 1 / 2))))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [hm, eventually_ge_atTop 1] with n hge hn
  rw [← two_pow_mul_stdNormalCDF_eq n]
  have harg_nn : 0 ≤ Real.sqrt (8 / (n : ℝ)) * ((m n : ℝ) - (criticalM n : ℝ) + 1 / 2) := by
    have h1 : (criticalM n : ℝ) ≤ (m n : ℝ) := by exact_mod_cast hge
    exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hΦ_ge : (1 / 2 : ℝ) ≤
      stdNormalCDF (Real.sqrt (8 / (n : ℝ)) * ((m n : ℝ) - (criticalM n : ℝ) + 1 / 2)) := by
    rw [stdNormalCDF_eq_cdf]
    have hle := ProbabilityTheory.monotone_cdf (gaussianReal 0 1) harg_nn
    rwa [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hle
  have hsum_lt : (evenBinomPartialSum n (m n) : ℝ) ≤ (2 : ℝ) ^ (2 * n - 1) := by
    exact_mod_cast (evenBinomPartialSum_lt_two_pow hn (m n)).le
  rw [Real.norm_of_nonneg (chiGeneral_nonneg (hN n) n (m n)),
    Real.norm_of_nonneg (mul_nonneg (hN n) (by positivity)), chiGeneral_eq_mul_sum]
  calc
    N n * (evenBinomPartialSum n (m n) : ℝ)
      ≤ N n * (2 : ℝ) ^ (2 * n - 1) := mul_le_mul_of_nonneg_left hsum_lt (hN n)
    _ = 2 * (N n * ((2 : ℝ) ^ (2 * n - 1) * (1 / 2))) := by ring
    _ ≤ 2 * (N n * ((2 : ℝ) ^ (2 * n - 1) * stdNormalCDF _)) := by
        gcongr
        exact hN n

/-- **Corollary 3 (literal `- log_2` exponent)** (`main.tex:719-721`): because
$\log_2(\Phi(\alpha)) < 0$, the literal $\mathcal{O}(N 2^{2n - 1 - \log_2(\Phi(\alpha))})$ bound
also holds (with constant $1$). -/
theorem chiGeneral_isBigO_exp_literal {N : ℕ → ℝ} (hN : ∀ n, 0 ≤ N n) (m : ℕ → ℕ) :
    (fun n : ℕ ↦ chiGeneral (N n) n (m n)) =O[atTop]
      (fun n : ℕ ↦
        N n * (2 : ℝ) ^ (((2 * n - 1 : ℕ) : ℝ) -
          Real.logb 2 (stdNormalCDF (Real.sqrt (8 / (n : ℝ)) *
            ((m n : ℝ) - (criticalM n : ℝ) + 1 / 2))))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hΦ_pos : 0 < stdNormalCDF (Real.sqrt (8 / (n : ℝ)) *
      ((m n : ℝ) - (criticalM n : ℝ) + 1 / 2)) := by
    rw [stdNormalCDF_eq_cdf]
    exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  have hΦ_le1 : stdNormalCDF (Real.sqrt (8 / (n : ℝ)) *
      ((m n : ℝ) - (criticalM n : ℝ) + 1 / 2)) ≤ 1 := by
    rw [stdNormalCDF_eq_cdf]
    exact ProbabilityTheory.cdf_le_one _ _
  have hlog_nonpos : Real.logb 2 (stdNormalCDF (Real.sqrt (8 / (n : ℝ)) *
      ((m n : ℝ) - (criticalM n : ℝ) + 1 / 2))) ≤ 0 := by
    rw [Real.logb_nonpos_iff (by norm_num : (1 : ℝ) < 2) hΦ_pos]
    exact hΦ_le1
  have hrpow : (2 : ℝ) ^ (2 * n - 1) ≤
      (2 : ℝ) ^ (((2 * n - 1 : ℕ) : ℝ) -
        Real.logb 2 (stdNormalCDF (Real.sqrt (8 / (n : ℝ)) *
          ((m n : ℝ) - (criticalM n : ℝ) + 1 / 2)))) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hsum_le : (evenBinomPartialSum n (m n) : ℝ) ≤ (2 : ℝ) ^ (2 * n - 1) := by
    exact_mod_cast (evenBinomPartialSum_lt_two_pow hn (m n)).le
  rw [Real.norm_of_nonneg (chiGeneral_nonneg (hN n) n (m n)),
    Real.norm_of_nonneg (mul_nonneg (hN n) (by positivity)), one_mul, chiGeneral_eq_mul_sum]
  exact mul_le_mul_of_nonneg_left (le_trans hsum_le hrpow) (hN n)

end Papers.arxiv_2302_02654
