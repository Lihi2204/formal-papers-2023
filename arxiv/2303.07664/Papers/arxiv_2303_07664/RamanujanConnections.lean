module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun K. Rathie, Mykola A. Shpot, "Two
   closed-form evaluations for the generalized hypergeometric function ${}_4F_3(\frac1{16})$",
   arXiv:2303.07664, https://arxiv.org/abs/2303.07664. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import PaperLib.Analysis.SpecialFunctions.Clausen
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2303_07664.ClausenEvaluations
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import PaperLib.Analysis.SpecialFunctions.LogSine
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Real.GoldenRatio
import Papers.arxiv_2303_07664.ThreeF2Evaluations
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Ramanujan Connections, Binomial Harmonic Sums, and Odd Harmonic Series

This module formalizes the binomial, harmonic, Gamma, and polylogarithmic series identities
connecting the ${}_3F_2(\pm 1/4)$ evaluations to Ramanujan's notebooks and subsequent literature
from Section 4 of Arjun K. Rathie and Mykola A. Shpot, *"Two closed-form evaluations for the
generalized hypergeometric function ${}_4F_3(\frac1{16})$"* (`arXiv:2303.07664`):

1. **Normalized central binomials, Ramanujan/Zucker sums, harmonic/digamma bridge, and
   half-integer Gamma formula**:
   - Factorial and double-factorial expressions for `Real.centralBinomHalf`.
   - Ramanujan's binomial series and Zucker's $L_{-3}(2)$ series for ${}_3F_2(1/4)$.
   - Exact relation $H_n = \gamma_E + \psi(n + 1)$ and the Euler–Mascheroni limit.
   - Exact half-integer Gamma identity $\Gamma(n + 3/2) = \frac{\sqrt{\pi}}{2} 4^{-n}
     \frac{(2n+1)!}{n!}$ together with disproofs of the $2^{-n}$ variant for all $n \ge 1$.
2. **Inverse central-binomial harmonic sum and Pelissetto–Vicari identity**:
   - Beta-integral and generating-series evaluation of $\sum_{n=0}^\infty \frac{1}{\binom{2n}{n}
     (2n+1)}$ and $\sum_{n=0}^\infty \frac{H_n}{\binom{2n}{n}(2n+1)}$.
   - Pelissetto–Vicari Gamma–digamma series in both Clausen and trigamma forms.
   - Combined equality chain linking ${}_3F_2(1/4)$, the binomial series, the inverse-binomial
     harmonic series, and $\mathrm{Cl}_2(\pi / 3)$.
3. **Alternating series and Ramanujan's odd harmonic sum**:
   - Zucker's alternating binomial sum summing to $\pi^2 / 10$.
   - Odd harmonic numbers `oddHarmonicNum`, harmonic and digamma identities, and Ramanujan's series
     `ramanujanOddHarmonicSum` evaluated at $1 / \sqrt{5}$ to $\pi^2 / 20$.
   - Combined equality chain linking ${}_3F_2(-1/4)$, the alternating binomial series, the
     scaled odd-harmonic series, and $\pi^2 / 10$.

## Main declarations

* `Papers.arxiv_2303_07664.centralBinomHalf_eq_factorial`,
  `Papers.arxiv_2303_07664.centralBinomHalf_eq_doubleFactorial`,
  `Papers.arxiv_2303_07664.hasSum_berndt_ramanujan_sum`,
  `Papers.arxiv_2303_07664.tsum_berndt_ramanujan_sum`,
  `Papers.arxiv_2303_07664.hasSum_zucker_two_thirteen`,
  `Papers.arxiv_2303_07664.tsum_zucker_two_thirteen`.
* `Papers.arxiv_2303_07664.harmonic_eq_eulerMascheroni_add_digamma`,
  `Papers.arxiv_2303_07664.tendsto_harmonic_sub_log_eq_eulerMascheroni`,
  `Papers.arxiv_2303_07664.gamma_nat_add_three_halves_eq`,
  `Papers.arxiv_2303_07664.gamma_nat_add_three_halves_paper_false`,
  `Papers.arxiv_2303_07664.gamma_nat_add_three_halves_paper_false_one`.
* `Papers.arxiv_2303_07664.hasSum_inv_centralBinom_mul_two_add_one`,
  `Papers.arxiv_2303_07664.tsum_inv_centralBinom_mul_two_add_one`,
  `Papers.arxiv_2303_07664.hasSum_inv_centralBinom_harmonic`,
  `Papers.arxiv_2303_07664.tsum_inv_centralBinom_harmonic`,
  `Papers.arxiv_2303_07664.hasSum_pelissetto_vicari`,
  `Papers.arxiv_2303_07664.pelissetto_vicari_eq_clausen`,
  `Papers.arxiv_2303_07664.pelissetto_vicari_eq_polygamma`,
  `Papers.arxiv_2303_07664.ramanujan_clausen_pi_div_three_chain`.
* `Papers.arxiv_2303_07664.hasSum_zucker_three_nine`,
  `Papers.arxiv_2303_07664.tsum_zucker_three_nine`,
  `Papers.arxiv_2303_07664.oddHarmonicNum`, `Papers.arxiv_2303_07664.oddHarmonicNum_def`,
  `Papers.arxiv_2303_07664.oddHarmonicNum_zero`, `Papers.arxiv_2303_07664.oddHarmonicNum_succ`,
  `Papers.arxiv_2303_07664.oddHarmonicNum_eq_sum_Icc`,
  `Papers.arxiv_2303_07664.oddHarmonicNum_eq_harmonic`,
  `Papers.arxiv_2303_07664.oddHarmonicNum_eq_digamma`,
  `Papers.arxiv_2303_07664.ramanujanOddHarmonicSum`,
  `Papers.arxiv_2303_07664.ramanujanOddHarmonicSum_def`,
  `Papers.arxiv_2303_07664.hasSum_ramanujanOddHarmonicSum_inv_sqrt_five`,
  `Papers.arxiv_2303_07664.ramanujanOddHarmonicSum_inv_sqrt_five`,
  `Papers.arxiv_2303_07664.ramanujan_pi_sq_div_ten_chain`.

## Source correspondence

* `main.tex` (Section 4):
  - `\eqref{BC}` (`main.tex:323-326`): `centralBinomHalf_eq_factorial`,
    `centralBinomHalf_eq_doubleFactorial`.
  - `\eqref{BS}` (`main.tex:318-321`): `hasSum_berndt_ramanujan_sum`,
    `tsum_berndt_ramanujan_sum`.
  - `\eqref{BZ}` (`main.tex:336-339`): `hasSum_zucker_two_thirteen`, `tsum_zucker_two_thirteen`.
  - `\eqref{Hn}` (`main.tex:361-365`): `harmonic_eq_eulerMascheroni_add_digamma`,
    `tendsto_harmonic_sub_log_eq_eulerMascheroni`.
  - `main.tex:368`: `gamma_nat_add_three_halves_eq`, `gamma_nat_add_three_halves_paper_false`,
    `gamma_nat_add_three_halves_paper_false_one`.
  - `\eqref{PV}` (`main.tex:349-354`): `hasSum_pelissetto_vicari`,
    `pelissetto_vicari_eq_clausen`, `pelissetto_vicari_eq_polygamma`.
  - `\eqref{IB}` (`main.tex:371-374`): `hasSum_inv_centralBinom_harmonic`,
    `tsum_inv_centralBinom_harmonic`.
  - `\eqref{R1}` (`main.tex:376-381`): `ramanujan_clausen_pi_div_three_chain`.
  - `\eqref{BZ9}` (`main.tex:394-396`): `hasSum_zucker_three_nine`, `tsum_zucker_three_nine`.
  - `\eqref{RS}` (`main.tex:398-400, 410-412`): `oddHarmonicNum`, `oddHarmonicNum_eq_sum_Icc`,
    `oddHarmonicNum_eq_harmonic`, `oddHarmonicNum_eq_digamma`, `ramanujanOddHarmonicSum`,
    `hasSum_ramanujanOddHarmonicSum_inv_sqrt_five`, `ramanujanOddHarmonicSum_inv_sqrt_five`.
  - `\eqref{R2}` (`main.tex:402-407`): `ramanujan_pi_sq_div_ten_chain`.

## Formalization Notes

* `main.tex:368` writes $\Gamma(n + 3/2) = \frac{\sqrt{\pi}}{2} 2^{-n} \frac{(2n+1)!}{n!}$ in
  place of the factor $4^{-n}$. For $n = 0$ both sides agree, whereas for every $n \ge 1$ the
  formula with $2^{-n}$ does not hold (`gamma_nat_add_three_halves_paper_false_one`,
  `gamma_nat_add_three_halves_paper_false`). The corrected identity with factor $4^{-n}$ is
  proved in `gamma_nat_add_three_halves_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_07664

open Filter Finset MeasureTheory Set
open scoped Nat Topology

/-! ### 1. Central Binomials, Ramanujan/Zucker Series, Harmonic Numbers, and Gamma Formula -/

section RemarkThreePrelims

private lemma centralBinom_mul_factorial_sq (k : ℕ) :
    Nat.centralBinom k * k.factorial ^ 2 = (2 * k).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
  rw [← Nat.centralBinom_eq_two_mul_choose, show 2 * k - k = k by omega] at h
  calc
    Nat.centralBinom k * k.factorial ^ 2
        = Nat.centralBinom k * k.factorial * k.factorial := by ring
    _ = (2 * k).factorial := h

private lemma centralBinomHalf_eq_div_two_pow (k : ℕ) :
    Real.centralBinomHalf k = (Nat.centralBinom k : ℝ) / (2 : ℝ) ^ (2 * k) := by
  rw [Real.centralBinomHalf_def, show (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]]

/-- Factorial expression for the normalized central binomial coefficient:
`2^(-2k) * (2k)! / (k!)^2`. -/
theorem centralBinomHalf_eq_factorial (k : ℕ) :
    Real.centralBinomHalf k =
      (2 : ℝ) ^ (-(2 * k : ℤ)) * ((2 * k).factorial : ℝ) / ((k.factorial : ℝ) ^ 2) := by
  rw [centralBinomHalf_eq_div_two_pow]
  have hfac : ((2 * k).factorial : ℝ) = (Nat.centralBinom k : ℝ) * (k.factorial : ℝ) ^ 2 := by
    exact_mod_cast (centralBinom_mul_factorial_sq k).symm
  have hk : (k.factorial : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  have h2z : (2 : ℝ) ^ (-(2 * k : ℤ)) = ((2 : ℝ) ^ (2 * k))⁻¹ := by
    rw [show (-(2 * k : ℤ)) = -(((2 * k : ℕ) : ℤ)) by push_cast; rfl, zpow_neg, zpow_natCast]
  rw [hfac, h2z]
  field_simp [hk]

/-- Double-factorial expression for the normalized central binomial coefficient:
`(2k - 1)!! / (2k)!!`. -/
theorem centralBinomHalf_eq_doubleFactorial (k : ℕ) :
    Real.centralBinomHalf k = ((2 * k - 1 : ℕ)‼ : ℝ) / ((2 * k : ℕ)‼ : ℝ) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [centralBinomHalf_eq_factorial]
    have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have h2 : (2 * (m + 1)).factorial = (2 * (m + 1))‼ * (2 * m + 1)‼ := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_eq_mul_doubleFactorial]
    have h3 : (2 * (m + 1))‼ = 2 ^ (m + 1) * (m + 1).factorial :=
      Nat.doubleFactorial_two_mul (m + 1)
    have h2z : (2 : ℝ) ^ (-(2 * ((m + 1 : ℕ) : ℤ))) = ((2 : ℝ) ^ (2 * (m + 1)))⁻¹ := by
      rw [show (-(2 * ((m + 1 : ℕ) : ℤ))) = -(((2 * (m + 1) : ℕ) : ℤ)) by push_cast; rfl,
        zpow_neg, zpow_natCast]
    have hfac2 : ((2 * (m + 1)).factorial : ℝ) =
        ((2 * (m + 1) : ℕ)‼ : ℝ) * ((2 * m + 1 : ℕ)‼ : ℝ) := by
      exact_mod_cast h2
    have hdf : ((2 * (m + 1) : ℕ)‼ : ℝ) = (2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) := by
      exact_mod_cast h3
    have h2m_ne : ((2 * (m + 1) : ℕ)‼ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    have hm_ne : ((m + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [h1, h2z, hfac2]
    have hsq : ((2 * (m + 1) : ℕ)‼ : ℝ) ^ 2 =
        (2 : ℝ) ^ (2 * (m + 1)) * ((m + 1).factorial : ℝ) ^ 2 := by
      rw [hdf, mul_pow, ← pow_mul, mul_comm (m + 1) 2]
    calc
      ((2 : ℝ) ^ (2 * (m + 1)))⁻¹ * (((2 * (m + 1) : ℕ)‼ : ℝ) * ((2 * m + 1 : ℕ)‼ : ℝ)) /
          ((m + 1).factorial : ℝ) ^ 2
          = (((2 * (m + 1) : ℕ)‼ : ℝ) * ((2 * m + 1 : ℕ)‼ : ℝ)) /
              ((2 : ℝ) ^ (2 * (m + 1)) * ((m + 1).factorial : ℝ) ^ 2) := by
            field_simp [hm_ne]
      _ = (((2 * (m + 1) : ℕ)‼ : ℝ) * ((2 * m + 1 : ℕ)‼ : ℝ)) /
            ((2 * (m + 1) : ℕ)‼ : ℝ) ^ 2 := by rw [← hsq]
      _ = ((2 * m + 1 : ℕ)‼ : ℝ) / ((2 * (m + 1) : ℕ)‼ : ℝ) := by
            field_simp [h2m_ne]

/-- Ramanujan's binomial series evaluation (`HasSum` form):
$\sum_{k=0}^\infty \binom{2k}{k} \frac{1}{2^{4k+1}(2k+1)^2} =
\frac{3\sqrt{3}}{4}\sum_{k=0}^\infty \frac{1}{(3k+1)^2} - \frac{\pi^2}{6\sqrt{3}}$. -/
theorem hasSum_berndt_ramanujan_sum :
    HasSum
      (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / ((2 : ℝ) ^ (4 * k + 1) * (2 * (k : ℝ) + 1) ^ 2))
      ((3 * Real.sqrt 3 / 4) * (∑' k : ℕ, (1 : ℝ) / (3 * (k : ℝ) + 1) ^ 2) -
        Real.pi ^ 2 / (6 * Real.sqrt 3)) := by
  have hbase := (hasSum_threeF2_half_series (t := 1 / 2) (by norm_num)).mul_left (1 / 2 : ℝ)
  have h14 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
  rw [h14, threeF2_half_one_fourth_eq] at hbase
  have hrhs : (1 / 2 : ℝ) *
        ((1 / (2 * Real.sqrt 3)) * Real.polygamma 1 (1 / 3) - Real.pi ^ 2 / (3 * Real.sqrt 3)) =
      (3 * Real.sqrt 3 / 4) * (∑' k : ℕ, (1 : ℝ) / (3 * (k : ℝ) + 1) ^ 2) -
        Real.pi ^ 2 / (6 * Real.sqrt 3) := by
    rw [tsum_inv_three_mul_add_one_sq]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hsqrt3 : Real.sqrt 3 ≠ 0 := by positivity
    calc
      (1 / 2 : ℝ) * ((1 / (2 * Real.sqrt 3)) * Real.polygamma 1 (1 / 3) -
            Real.pi ^ 2 / (3 * Real.sqrt 3))
          = (3 * (Real.sqrt 3 * Real.sqrt 3) / (4 * 9 * Real.sqrt 3)) * Real.polygamma 1 (1 / 3) -
              Real.pi ^ 2 / (6 * Real.sqrt 3) := by
            rw [hsq]; field_simp [hsqrt3]; ring
      _ = (3 * Real.sqrt 3 / 4) * ((1 / 9 : ℝ) * Real.polygamma 1 (1 / 3)) -
            Real.pi ^ 2 / (6 * Real.sqrt 3) := by
            field_simp [hsqrt3]
  rw [hrhs] at hbase
  refine hbase.congr_fun fun k ↦ ?_
  have h2k : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  rw [centralBinomHalf_eq_div_two_pow, one_div, inv_pow,
    show 4 * k + 1 = 2 * k + 2 * k + 1 by omega, pow_add, pow_add, pow_one]
  field_simp [h2k]

/-- Ramanujan's binomial series evaluation (`tsum` form). -/
theorem tsum_berndt_ramanujan_sum :
    (∑' k : ℕ, (Nat.centralBinom k : ℝ) / ((2 : ℝ) ^ (4 * k + 1) * (2 * (k : ℝ) + 1) ^ 2)) =
      (3 * Real.sqrt 3 / 4) * (∑' k : ℕ, (1 : ℝ) / (3 * (k : ℝ) + 1) ^ 2) -
        Real.pi ^ 2 / (6 * Real.sqrt 3) :=
  hasSum_berndt_ramanujan_sum.tsum_eq

/-- Zucker's Dirichlet-$L$ form of the central-binomial sum (`HasSum` form):
$\sum_{k=0}^\infty \binom{2k}{k} \frac{1}{4^{2k}(2k+1)^2} = \frac{3\sqrt{3}}{4} L_{-3}(2)$. -/
theorem hasSum_zucker_two_thirteen :
    HasSum
      (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / ((4 : ℝ) ^ (2 * k) * (2 * (k : ℝ) + 1) ^ 2))
      ((3 * Real.sqrt 3 / 4) * zuckerLNegThreeTwo) := by
  have hbase := hasSum_threeF2_half_series (t := 1 / 2) (by norm_num)
  have h14 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
  rw [h14, threeF2_half_one_fourth_eq_clausen, clausen_two_pi_div_three_eq_zucker] at hbase
  refine hbase.congr_fun fun k ↦ ?_
  have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
  rw [Real.centralBinomHalf_def, one_div, inv_pow,
    show (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k by rw [pow_mul]; norm_num,
    pow_mul (4 : ℝ) 2 k, show (4 : ℝ) ^ 2 = 4 * 4 by norm_num, mul_pow]
  field_simp [h4k]

/-- Zucker's Dirichlet-$L$ form of the central-binomial sum (`tsum` form). -/
theorem tsum_zucker_two_thirteen :
    (∑' k : ℕ, (Nat.centralBinom k : ℝ) / ((4 : ℝ) ^ (2 * k) * (2 * (k : ℝ) + 1) ^ 2)) =
      (3 * Real.sqrt 3 / 4) * zuckerLNegThreeTwo :=
  hasSum_zucker_two_thirteen.tsum_eq

/-- Harmonic numbers expressed via Euler's constant and the real digamma function:
$H_n = \gamma_E + \psi(n + 1)$. -/
theorem harmonic_eq_eulerMascheroni_add_digamma (n : ℕ) :
    (harmonic n : ℝ) = Real.eulerMascheroniConstant + Real.digamma (n + 1) := by
  have hrec := Real.digamma_apply_add_nat (x := (1 : ℝ))
    (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) n
  rw [Real.digamma_one, add_comm (1 : ℝ) (n : ℝ)] at hrec
  rw [hrec]
  have hsum : (harmonic n : ℝ) = ∑ k ∈ Finset.range n, (1 + (k : ℝ))⁻¹ := by
    rw [harmonic]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm (k : ℝ) 1]
  rw [hsum]
  ring

/-- Euler–Mascheroni limit $\lim_{n \to \infty} (H_n - \log n) = \gamma_E$. -/
theorem tendsto_harmonic_sub_log_eq_eulerMascheroni :
    Filter.Tendsto (fun n : ℕ ↦ (harmonic n : ℝ) - Real.log n) Filter.atTop
      (𝓝 Real.eulerMascheroniConstant) :=
  Real.tendsto_harmonic_sub_log

/-- Half-integer Gamma evaluation:
$\Gamma(n + 3/2) = \frac{\sqrt{\pi}}{2} 4^{-n} \frac{(2n+1)!}{n!}$ for every $n \in \mathbb{N}$. -/
theorem gamma_nat_add_three_halves_eq (n : ℕ) :
    Real.Gamma ((n : ℝ) + 3 / 2) =
      (Real.sqrt Real.pi / 2) * (4 : ℝ) ^ (-(n : ℤ)) *
        (((2 * n + 1).factorial : ℝ) / (n.factorial : ℝ)) := by
  have hG := Real.Gamma_nat_add_one_add_half n
  have harg : (n : ℝ) + 3 / 2 = (n : ℝ) + 1 + 1 / 2 := by ring
  have hfac : ((2 * n + 1).factorial : ℝ) =
      ((2 * n + 1 : ℕ)‼ : ℝ) * ((2 * n : ℕ)‼ : ℝ) := by
    exact_mod_cast Nat.factorial_eq_mul_doubleFactorial (2 * n)
  have hdf : ((2 * n : ℕ)‼ : ℝ) = (2 : ℝ) ^ n * (n.factorial : ℝ) := by
    exact_mod_cast Nat.doubleFactorial_two_mul n
  have h4z : (4 : ℝ) ^ (-(n : ℤ)) = ((2 : ℝ) ^ (2 * n))⁻¹ := by
    rw [zpow_neg, zpow_natCast, show (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [harg, hG, hfac, hdf, h4z, pow_succ (2 : ℝ) n, two_mul n, pow_add (2 : ℝ) n n]
  field_simp [h2ne, hn_ne]

/-- For every $n \ge 1$, replacing $4^{-n}$ by $2^{-n}$ in the half-integer Gamma identity yields
an inequality. -/
theorem gamma_nat_add_three_halves_paper_false {n : ℕ} (hn : 1 ≤ n) :
    Real.Gamma ((n : ℝ) + 3 / 2) ≠
      (Real.sqrt Real.pi / 2) * (2 : ℝ) ^ (-(n : ℤ)) *
        (((2 * n + 1).factorial : ℝ) / (n.factorial : ℝ)) := by
  rw [gamma_nat_add_three_halves_eq]
  intro heq
  have hc : (Real.sqrt Real.pi / 2) * (((2 * n + 1).factorial : ℝ) / (n.factorial : ℝ)) ≠ 0 := by
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hnum : 0 < ((2 * n + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hden : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hpow : (4 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ) ^ (-(n : ℤ)) := by
    apply mul_right_cancel₀ hc
    linarith [heq]
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_inj] at hpow
  have hlt : (2 : ℝ) ^ n < (4 : ℝ) ^ n :=
    pow_lt_pow_left₀ (by norm_num : (2 : ℝ) < 4) (by norm_num) (by omega : n ≠ 0)
  linarith

/-- Explicit counterexample at $n = 1$ showing that $\Gamma(5/2) \ne \frac{\sqrt{\pi}}{2} 2^{-1}
\frac{3!}{1!}$. -/
theorem gamma_nat_add_three_halves_paper_false_one :
    Real.Gamma ((1 : ℕ) + 3 / 2 : ℝ) ≠
      (Real.sqrt Real.pi / 2) * (2 : ℝ) ^ (-(1 : ℤ)) *
        (((2 * 1 + 1).factorial : ℝ) / ((1 : ℕ).factorial : ℝ)) := by
  simpa using gamma_nat_add_three_halves_paper_false (n := 1) le_rfl

end RemarkThreePrelims

/-! ### 2. Inverse Binomial Harmonic Sum, Pelissetto–Vicari Identity, and Clausen Chain -/

section InverseBinomialHarmonic

private lemma beta_integral_self_mul_one_sub_pow (n : ℕ) :
    ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ n = 1 / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)) := by
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow
    (a := (n : ℝ) + 1) (b := (n : ℝ) + 1) (by positivity) (by positivity)
  have hcongr : ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ n =
      ∫ t in (0 : ℝ)..1, t ^ (((n : ℝ) + 1) - 1) * (1 - t) ^ (((n : ℝ) + 1) - 1) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [add_sub_cancel_right, Real.rpow_natCast, mul_pow]
  rw [hcongr, hbeta, ProbabilityTheory.beta]
  have hsum : ((n : ℝ) + 1) + ((n : ℝ) + 1) = (((2 * n + 1 : ℕ) : ℝ) + 1) := by
    push_cast; ring
  rw [hsum, Real.Gamma_nat_eq_factorial n, Real.Gamma_nat_eq_factorial (2 * n + 1),
    Nat.factorial_succ (2 * n), ← centralBinom_mul_factorial_sq n]
  push_cast
  have hcb : (Nat.centralBinom n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne'
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h2n : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hcb, hn, h2n]

private lemma harmonic_le_natCast (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith

private lemma prod_one_sub_le_one_fourth (t : ℝ) : t * (1 - t) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (t - 1 / 2)]

private lemma hasSum_harmonic_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * x ^ n) (-Real.log (1 - x) / (1 - x)) := by
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 0 else x ^ k / (k : ℝ)
  let b : ℕ → ℝ := fun m ↦ x ^ m
  have ha_norm : Summable (fun k : ℕ ↦ ‖a k‖) := by
    refine (summable_geometric_of_lt_one (abs_nonneg x) hx).of_nonneg_of_le
      (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
    cases k with
    | zero => simp [a]
    | succ k =>
      dsimp only [a]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1))]
      exact div_le_self (pow_nonneg (abs_nonneg x) _) (by
        have h : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
        exact h)
  have hb_norm : Summable (fun m : ℕ ↦ ‖b m‖) := by
    refine (summable_geometric_of_lt_one (abs_nonneg x) hx).congr fun m ↦ ?_
    dsimp only [b]
    rw [Real.norm_eq_abs, abs_pow]
  have ha_sum : HasSum a (-Real.log (1 - x)) := by
    have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hx
    rw [← hasSum_nat_add_iff' (f := a) 1]
    simp only [Finset.sum_range_one, a, ↓reduceIte, sub_zero]
    refine hlog.congr_fun fun k ↦ ?_
    simp
  have hb_sum : HasSum b ((1 - x)⁻¹) := hasSum_geometric_of_abs_lt_one hx
  have hprod := hasSum_sum_range_mul_of_summable_norm ha_norm hb_norm
  rw [ha_sum.tsum_eq, hb_sum.tsum_eq, ← div_eq_mul_inv] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  have hsplit : ∑ k ∈ Finset.range (n + 1), a k * b (n - k) =
      a 0 * b n + ∑ j ∈ Finset.range n, a (j + 1) * b (n - (j + 1)) := by
    rw [Finset.sum_range_succ']
    simp only [tsub_zero, add_comm]
  rw [hsplit]
  have ha0 : a 0 * b n = 0 := by simp [a]
  rw [ha0, zero_add, harmonic, Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  have hpow : x ^ (j + 1) * x ^ (n - (j + 1)) = x ^ n := by
    rw [← pow_add, show j + 1 + (n - (j + 1)) = n by omega]
  dsimp only [a, b]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  push_cast
  calc
    ((j : ℝ) + 1)⁻¹ * x ^ n
        = (x ^ (j + 1) * x ^ (n - (j + 1))) / ((j : ℝ) + 1) := by rw [hpow, div_eq_inv_mul]
    _ = x ^ (j + 1) / ((j : ℝ) + 1) * x ^ (n - (j + 1)) := by ring

private lemma inv_centralBinom_mul_eq_integral_inv_quad (g : ℝ → ℝ)
    (hg_series : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * (t * (1 - t)) ^ n) (g t)) :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)))
      (∫ t in (0 : ℝ)..1, g t) := by
  let F : ℕ → ℝ → ℝ := fun n t ↦ (harmonic n : ℝ) * (t * (1 - t)) ^ n
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioc 0 1)) := fun n ↦
    (continuous_const.mul
      ((continuous_id.mul (continuous_const.sub continuous_id)).pow n)).integrableOn_Ioc
  have hnorm_eq : ∀ n : ℕ,
      ∫ t in Set.Ioc (0 : ℝ) 1, ‖F n t‖ =
        (harmonic n : ℝ) / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)) := by
    intro n
    have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖F n t‖ = F n t := fun t ht ↦
      Real.norm_of_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (by
        rw [harmonic]; positivity))
        (pow_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)) _))
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, beta_integral_self_mul_one_sub_pow]
    ring
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, ‖F n t‖) := by
    have hmaj : Summable (fun n : ℕ ↦ (n : ℝ) * (1 / 4 : ℝ) ^ n) := by
      simpa using (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 4 : ℝ))
        (by norm_num)).summable
    refine hmaj.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    have hle_on : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖F n t‖ ≤ (n : ℝ) * (1 / 4 : ℝ) ^ n := by
      intro t ht
      have ht_nn : 0 ≤ t * (1 - t) := mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)
      have hharm_nn : (0 : ℝ) ≤ (harmonic n : ℝ) :=
        Rat.cast_nonneg.mpr (by rw [harmonic]; positivity)
      rw [Real.norm_of_nonneg (mul_nonneg hharm_nn (pow_nonneg ht_nn n))]
      exact mul_le_mul (harmonic_le_natCast n)
        (pow_le_pow_left₀ ht_nn (prod_one_sub_le_one_fourth t) n) (pow_nonneg ht_nn n)
        (Nat.cast_nonneg n)
    have hle := setIntegral_mono_on (hF_int n).norm
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hle_on
    simpa [Real.volume_Ioc, sub_zero, one_smul] using hle
  have hint_eq : ∀ n : ℕ,
      ∫ t in Set.Ioc (0 : ℝ) 1, F n t =
        (harmonic n : ℝ) / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)) := by
    intro n
    have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖F n t‖ = F n t := fun t ht ↦
      Real.norm_of_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (by
        rw [harmonic]; positivity))
        (pow_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)) _))
    rw [← setIntegral_congr_fun measurableSet_Ioc hcongr, hnorm_eq n]
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  simp_rw [hint_eq] at hsum_int
  have htsum : ∫ t in Set.Ioc (0 : ℝ) 1, ∑' n : ℕ, F n t = ∫ t in (0 : ℝ)..1, g t := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact (hg_series t ht).tsum_eq
  rwa [htsum] at hsum_int

private lemma quad_one_sub_add_sq_pos (t : ℝ) : 0 < 1 - t + t ^ 2 := by
  nlinarith [sq_nonneg (t - 1 / 2)]

private lemma one_sub_add_sq_tan_subst (θ : ℝ) (hθ : Real.cos θ ≠ 0) :
    1 - (1 / 2 + (Real.sqrt 3 / 2) * Real.tan θ) +
        (1 / 2 + (Real.sqrt 3 / 2) * Real.tan θ) ^ 2 =
      3 / (4 * Real.cos θ ^ 2) := by
  rw [Real.tan_eq_sin_div_cos]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsc := Real.sin_sq_add_cos_sq θ
  field_simp [hθ]
  ring_nf
  rw [hsq]
  linear_combination 12 * hsc

private lemma tan_subst_endpoint_neg :
    1 / 2 + (Real.sqrt 3 / 2) * Real.tan (-(Real.pi / 6)) = 0 := by
  rw [Real.tan_neg, Real.tan_pi_div_six]
  have hsqrt3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hsqrt3]
  ring

private lemma tan_subst_endpoint_pos :
    1 / 2 + (Real.sqrt 3 / 2) * Real.tan (Real.pi / 6) = 1 := by
  rw [Real.tan_pi_div_six]
  have hsqrt3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hsqrt3]
  ring

private lemma integral_inv_one_sub_add_sq :
    ∫ t in (0 : ℝ)..1, 1 / (1 - t + t ^ 2) = 2 * Real.pi / (3 * Real.sqrt 3) := by
  let psi : ℝ → ℝ := fun θ ↦ 1 / 2 + (Real.sqrt 3 / 2) * Real.tan θ
  let psi' : ℝ → ℝ := fun θ ↦ (Real.sqrt 3 / 2) * (1 / Real.cos θ ^ 2)
  have hmem_Ioo : ∀ θ ∈ Set.uIcc (-(Real.pi / 6)) (Real.pi / 6),
      θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun θ hθ ↦ by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    exact ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
  have hderiv : ∀ θ ∈ Set.uIcc (-(Real.pi / 6)) (Real.pi / 6), HasDerivAt psi (psi' θ) θ :=
    fun θ hθ ↦ by
      have htan := Real.hasDerivAt_tan_of_mem_Ioo (hmem_Ioo θ hθ)
      simpa [psi, psi'] using (htan.const_mul (Real.sqrt 3 / 2)).const_add (1 / 2)
  have hcont_deriv : ContinuousOn psi' (Set.uIcc (-(Real.pi / 6)) (Real.pi / 6)) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.div continuousOn_const
      (Real.continuous_cos.continuousOn.pow 2) fun θ hθ ↦ ?_)
    exact pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo (hmem_Ioo θ hθ)).ne'
  have hcont_g : Continuous (fun t : ℝ ↦ 1 / (1 - t + t ^ 2)) :=
    continuous_const.div (by fun_prop) fun t ↦ (quad_one_sub_add_sq_pos t).ne'
  have hcomp := intervalIntegral.integral_comp_mul_deriv hderiv hcont_deriv hcont_g
  rw [show psi (-(Real.pi / 6)) = 0 from tan_subst_endpoint_neg,
    show psi (Real.pi / 6) = 1 from tan_subst_endpoint_pos] at hcomp
  dsimp only [Function.comp_def] at hcomp
  rw [← hcomp]
  have hcongr : ∫ θ in (-(Real.pi / 6))..(Real.pi / 6), (1 / (1 - psi θ + psi θ ^ 2)) * psi' θ =
      ∫ _θ in (-(Real.pi / 6))..(Real.pi / 6), (2 / Real.sqrt 3 : ℝ) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo (hmem_Ioo θ hθ)).ne'
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt3 : Real.sqrt 3 ≠ 0 := by positivity
    dsimp only [psi, psi']
    rw [one_sub_add_sq_tan_subst θ hcos]
    field_simp [hcos, hsqrt3]
    rw [hsq]
    ring
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Inverse central-binomial series (`HasSum` form):
$\sum_{n=0}^\infty \frac{1}{\binom{2n}{n}(2n+1)} = \frac{2\pi}{3\sqrt{3}}$. -/
theorem hasSum_inv_centralBinom_mul_two_add_one :
    HasSum (fun n : ℕ ↦ 1 / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)))
      (2 * Real.pi / (3 * Real.sqrt 3)) := by
  let F : ℕ → ℝ → ℝ := fun n t ↦ (t * (1 - t)) ^ n
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioc 0 1)) := fun n ↦
    ((continuous_id.mul (continuous_const.sub continuous_id)).pow n).integrableOn_Ioc
  have hnorm_eq : ∀ n : ℕ,
      ∫ t in Set.Ioc (0 : ℝ) 1, ‖F n t‖ =
        1 / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)) := by
    intro n
    have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖F n t‖ = F n t := fun t ht ↦
      Real.norm_of_nonneg (pow_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)) _)
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact beta_integral_self_mul_one_sub_pow n
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, ‖F n t‖) := by
    have hmaj : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine hmaj.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    have hle_on : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖F n t‖ ≤ (1 / 4 : ℝ) ^ n := fun t ht ↦ by
      have ht_nn : 0 ≤ t * (1 - t) := mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)
      rw [Real.norm_of_nonneg (pow_nonneg ht_nn n)]
      exact pow_le_pow_left₀ ht_nn (prod_one_sub_le_one_fourth t) n
    have hle := setIntegral_mono_on (hF_int n).norm
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hle_on
    simpa [Real.volume_Ioc, sub_zero, one_smul] using hle
  have hint_eq : ∀ n : ℕ,
      ∫ t in Set.Ioc (0 : ℝ) 1, F n t =
        1 / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)) := by
    intro n
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact beta_integral_self_mul_one_sub_pow n
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  simp_rw [hint_eq] at hsum_int
  have htsum : ∫ t in Set.Ioc (0 : ℝ) 1, ∑' n : ℕ, F n t =
      2 * Real.pi / (3 * Real.sqrt 3) := by
    rw [← integral_inv_one_sub_add_sq, ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_abs : |t * (1 - t)| < 1 := by
      rw [abs_of_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2))]
      linarith [prod_one_sub_le_one_fourth t]
    have hgeo := hasSum_geometric_of_abs_lt_one ht_abs
    rw [hgeo.tsum_eq, one_div]
    congr 1
    ring
  rwa [htsum] at hsum_int

/-- Inverse central-binomial series (`tsum` form). -/
theorem tsum_inv_centralBinom_mul_two_add_one :
    (∑' n : ℕ, 1 / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1))) =
      2 * Real.pi / (3 * Real.sqrt 3) :=
  hasSum_inv_centralBinom_mul_two_add_one.tsum_eq

private lemma integral_log_two_cos_zero_pi_div_six :
    ∫ θ in (0 : ℝ)..(Real.pi / 6), Real.log (2 * Real.cos θ) =
      (1 / 3 : ℝ) * Real.multipleClausen [2] (Real.pi / 3) := by
  let g : ℝ → ℝ := fun phi ↦ Real.log |2 * Real.sin (phi / 2)|
  have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 6), Real.log (2 * Real.cos θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 6), g (Real.pi - 2 * θ) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 6)] at hθ
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
    have hsin : Real.sin ((Real.pi - 2 * θ) / 2) = Real.cos θ := by
      rw [show (Real.pi - 2 * θ) / 2 = Real.pi / 2 - θ by ring, Real.sin_pi_div_two_sub]
    dsimp only [g]
    rw [hsin, abs_of_pos (mul_pos two_pos hcos_pos)]
  have hscale : ∫ θ in (0 : ℝ)..(Real.pi / 6), g (Real.pi - 2 * θ) =
      (2 : ℝ)⁻¹ * ∫ u in (0 : ℝ)..(Real.pi / 3), g (Real.pi - u) := by
    have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ g (Real.pi - u))
      (c := (2 : ℝ)) (a := (0 : ℝ)) (b := Real.pi / 6)
    rw [mul_zero, show (2 : ℝ) * (Real.pi / 6) = Real.pi / 3 by ring, smul_eq_mul] at hcomp
    exact hcomp two_ne_zero
  have hshift : ∫ u in (0 : ℝ)..(Real.pi / 3), g (Real.pi - u) =
      ∫ phi in (2 * Real.pi / 3)..Real.pi, g phi := by
    have hcomp := intervalIntegral.integral_comp_sub_left g Real.pi
      (a := (0 : ℝ)) (b := Real.pi / 3)
    rw [sub_zero, show Real.pi - Real.pi / 3 = 2 * Real.pi / 3 by ring] at hcomp
    exact hcomp
  have hint_left := Real.intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow
    1 0 0 (2 * Real.pi / 3)
  have hint_right := Real.intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow
    1 0 (2 * Real.pi / 3) Real.pi
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint_left hint_right
  simp_rw [pow_zero, one_mul, pow_one] at hadj
  have hls_pi : Real.logSine 2 0 Real.pi = 0 := by
    rw [logSine_two_eq_multipleClausen, multipleClausen_two_eq_tsum_sin]
    have hzero : (fun n : ℕ ↦ Real.sin ((n + 1 : ℝ) * Real.pi) / ((n + 1 : ℝ) ^ 2)) =
        fun _ ↦ 0 := by
      funext n
      rw [show (n + 1 : ℝ) * Real.pi = ((n + 1 : ℕ) : ℝ) * Real.pi by push_cast; rfl,
        Real.sin_nat_mul_pi, zero_div]
    rw [hzero, tsum_zero]
  have hsplit_val : ∫ phi in (2 * Real.pi / 3)..Real.pi, g phi =
      Real.logSine 2 0 (2 * Real.pi / 3) - Real.logSine 2 0 Real.pi := by
    rw [Real.logSine_def, Real.logSine_def]
    simp only [pow_zero, one_mul, show 2 - 1 - 0 = 1 by norm_num, pow_one]
    dsimp only [g] at hadj ⊢
    linarith
  rw [hcongr, hscale, hshift, hsplit_val, hls_pi, sub_zero, logSine_two_two_pi_div_three_eq,
    logSine_two_eq_multipleClausen]
  ring

private lemma integral_neg_log_div_one_sub_add_sq :
    ∫ t in (0 : ℝ)..1, -Real.log (1 - t + t ^ 2) / (1 - t + t ^ 2) =
      8 / (3 * Real.sqrt 3) * Real.multipleClausen [2] (Real.pi / 3) -
        2 * Real.pi / (3 * Real.sqrt 3) * Real.log 3 := by
  let psi : ℝ → ℝ := fun θ ↦ 1 / 2 + (Real.sqrt 3 / 2) * Real.tan θ
  let psi' : ℝ → ℝ := fun θ ↦ (Real.sqrt 3 / 2) * (1 / Real.cos θ ^ 2)
  have hmem_Ioo : ∀ θ ∈ Set.uIcc (-(Real.pi / 6)) (Real.pi / 6),
      θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun θ hθ ↦ by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    exact ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
  have hderiv : ∀ θ ∈ Set.uIcc (-(Real.pi / 6)) (Real.pi / 6), HasDerivAt psi (psi' θ) θ :=
    fun θ hθ ↦ by
      have htan := Real.hasDerivAt_tan_of_mem_Ioo (hmem_Ioo θ hθ)
      simpa [psi, psi'] using (htan.const_mul (Real.sqrt 3 / 2)).const_add (1 / 2)
  have hcont_deriv : ContinuousOn psi' (Set.uIcc (-(Real.pi / 6)) (Real.pi / 6)) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.div continuousOn_const
      (Real.continuous_cos.continuousOn.pow 2) fun θ hθ ↦ ?_)
    exact pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo (hmem_Ioo θ hθ)).ne'
  have hcont_g : Continuous (fun t : ℝ ↦ -Real.log (1 - t + t ^ 2) / (1 - t + t ^ 2)) :=
    (Continuous.log (by fun_prop) fun t ↦ (quad_one_sub_add_sq_pos t).ne').neg.div (by fun_prop)
      fun t ↦ (quad_one_sub_add_sq_pos t).ne'
  have hcomp := intervalIntegral.integral_comp_mul_deriv hderiv hcont_deriv hcont_g
  rw [show psi (-(Real.pi / 6)) = 0 from tan_subst_endpoint_neg,
    show psi (Real.pi / 6) = 1 from tan_subst_endpoint_pos] at hcomp
  dsimp only [Function.comp_def] at hcomp
  rw [← hcomp]
  have hcongr : ∫ θ in (-(Real.pi / 6))..(Real.pi / 6),
        (-Real.log (1 - psi θ + psi θ ^ 2) / (1 - psi θ + psi θ ^ 2)) * psi' θ =
      (2 / Real.sqrt 3) * ∫ θ in (-(Real.pi / 6))..(Real.pi / 6),
        (2 * Real.log (2 * Real.cos θ) - Real.log 3) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (hmem_Ioo θ hθ)
    have hcos : Real.cos θ ≠ 0 := hcos_pos.ne'
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt3 : Real.sqrt 3 ≠ 0 := by positivity
    have hlog_eq : -Real.log (3 / (4 * Real.cos θ ^ 2)) =
        2 * Real.log (2 * Real.cos θ) - Real.log 3 := by
      have h4 : 4 * Real.cos θ ^ 2 = (2 * Real.cos θ) ^ 2 := by ring
      rw [h4, Real.log_div (by norm_num) (pow_ne_zero 2 (mul_pos two_pos hcos_pos).ne'),
        Real.log_pow, Nat.cast_ofNat]
      ring
    dsimp only [psi, psi']
    rw [one_sub_add_sq_tan_subst θ hcos, hlog_eq]
    field_simp [hcos, hsqrt3]
    rw [hsq]
    ring
  have hcont_cos : ContinuousOn (fun θ : ℝ ↦ Real.log (2 * Real.cos θ))
      (Set.uIcc (-(Real.pi / 6)) (Real.pi / 6)) := by
    refine ContinuousOn.log (by fun_prop) fun θ hθ ↦ ?_
    exact (mul_pos two_pos (Real.cos_pos_of_mem_Ioo (hmem_Ioo θ hθ))).ne'
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (-(Real.pi / 6)) (Real.pi / 6) := by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hint_left : IntervalIntegrable (fun θ : ℝ ↦ Real.log (2 * Real.cos θ))
      volume (-(Real.pi / 6)) 0 :=
    (hcont_cos.mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc h0_mem)).intervalIntegrable
  have hint_right : IntervalIntegrable (fun θ : ℝ ↦ Real.log (2 * Real.cos θ))
      volume 0 (Real.pi / 6) :=
    (hcont_cos.mono (Set.uIcc_subset_uIcc h0_mem Set.right_mem_uIcc)).intervalIntegrable
  have heven : ∫ θ in (-(Real.pi / 6))..(Real.pi / 6), Real.log (2 * Real.cos θ) =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 6), Real.log (2 * Real.cos θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
    have hcomp_neg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi / 6)
      (fun θ ↦ Real.log (2 * Real.cos θ))
    rw [neg_zero] at hcomp_neg
    have hneg_eq : ∫ θ in (0 : ℝ)..(Real.pi / 6), Real.log (2 * Real.cos (-θ)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 6), Real.log (2 * Real.cos θ) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Real.cos_neg]
    rw [hneg_eq] at hcomp_neg
    linarith
  have hint_2cos : IntervalIntegrable (fun θ : ℝ ↦ 2 * Real.log (2 * Real.cos θ))
      volume (-(Real.pi / 6)) (Real.pi / 6) :=
    ((hint_left.trans hint_right).const_mul 2)
  rw [hcongr, intervalIntegral.integral_sub hint_2cos intervalIntegrable_const,
    intervalIntegral.integral_const_mul, heven, integral_log_two_cos_zero_pi_div_six,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Inverse central-binomial harmonic sum (`HasSum` form):
$\sum_{n=0}^\infty \frac{H_n}{\binom{2n}{n}(2n+1)} =
\frac{8}{3\sqrt{3}}\mathrm{Cl}_2(\pi/3) - \frac{2\pi}{3\sqrt{3}}\log 3$. -/
theorem hasSum_inv_centralBinom_harmonic :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)))
      (8 / (3 * Real.sqrt 3) * Real.multipleClausen [2] (Real.pi / 3) -
        2 * Real.pi / (3 * Real.sqrt 3) * Real.log 3) := by
  let g : ℝ → ℝ := fun t ↦ -Real.log (1 - t + t ^ 2) / (1 - t + t ^ 2)
  have hg_series : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * (t * (1 - t)) ^ n) (g t) := by
    intro t ht
    have ht_abs : |t * (1 - t)| < 1 := by
      rw [abs_of_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2))]
      linarith [prod_one_sub_le_one_fourth t]
    have hsum := hasSum_harmonic_mul_pow ht_abs
    rwa [show 1 - t * (1 - t) = 1 - t + t ^ 2 by ring] at hsum
  have h := inv_centralBinom_mul_eq_integral_inv_quad g hg_series
  rwa [integral_neg_log_div_one_sub_add_sq] at h

/-- Inverse central-binomial harmonic sum (`tsum` form). -/
theorem tsum_inv_centralBinom_harmonic :
    (∑' n : ℕ, (harmonic n : ℝ) / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1))) =
      8 / (3 * Real.sqrt 3) * Real.multipleClausen [2] (Real.pi / 3) -
        2 * Real.pi / (3 * Real.sqrt 3) * Real.log 3 :=
  hasSum_inv_centralBinom_harmonic.tsum_eq

private lemma gamma_digamma_term_eq (n : ℕ) :
    Real.Gamma (n + 1) * Real.digamma (n + 1) / Real.Gamma (n + 3 / 2) *
        (4 : ℝ) ^ (-(n : ℤ)) =
      (2 / Real.sqrt Real.pi) *
        ((harmonic n : ℝ) / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)) -
          Real.eulerMascheroniConstant *
            (1 / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)))) := by
  rw [Real.Gamma_nat_eq_factorial n, gamma_nat_add_three_halves_eq n,
    harmonic_eq_eulerMascheroni_add_digamma n, Nat.factorial_succ (2 * n),
    ← centralBinom_mul_factorial_sq n]
  push_cast
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h4z : (4 : ℝ) ^ (-(n : ℤ)) ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 4) _).ne'
  have hcb : (Nat.centralBinom n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne'
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h2n : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpi, h4z, hcb, hn, h2n]
  ring

/-- Pelissetto–Vicari Gamma–digamma series evaluation (`HasSum` form). -/
theorem hasSum_pelissetto_vicari :
    HasSum
      (fun n : ℕ ↦
        Real.Gamma (n + 1) * Real.digamma (n + 1) / Real.Gamma (n + 3 / 2) *
          (4 : ℝ) ^ (-(n : ℤ)))
      ((8 / (3 * Real.sqrt Real.pi)) *
        ((2 / Real.sqrt 3) * Real.multipleClausen [2] (Real.pi / 3) -
          (Real.pi * Real.sqrt 3 / 6) * (Real.eulerMascheroniConstant + Real.log 3))) := by
  have hcomb := (hasSum_inv_centralBinom_harmonic.sub
    (hasSum_inv_centralBinom_mul_two_add_one.mul_left Real.eulerMascheroniConstant)).mul_left
    (2 / Real.sqrt Real.pi)
  have hval : (2 / Real.sqrt Real.pi) *
        ((8 / (3 * Real.sqrt 3) * Real.multipleClausen [2] (Real.pi / 3) -
            2 * Real.pi / (3 * Real.sqrt 3) * Real.log 3) -
          Real.eulerMascheroniConstant * (2 * Real.pi / (3 * Real.sqrt 3))) =
      (8 / (3 * Real.sqrt Real.pi)) *
        ((2 / Real.sqrt 3) * Real.multipleClausen [2] (Real.pi / 3) -
          (Real.pi * Real.sqrt 3 / 6) * (Real.eulerMascheroniConstant + Real.log 3)) := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt3 : Real.sqrt 3 ≠ 0 := by positivity
    have hsqrtpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsqrt3, hsqrtpi]
    rw [hsq3]
    ring
  rw [hval] at hcomb
  exact hcomb.congr_fun fun n ↦ gamma_digamma_term_eq n

/-- Pelissetto–Vicari relation in Clausen form:
$\frac{3\sqrt{\pi}}{8}\sum_{n=0}^\infty \frac{\Gamma(n+1)\psi(n+1)}{\Gamma(n+3/2)} 4^{-n} +
\frac{\pi\sqrt{3}}{6}(\gamma_E + \log 3) = \frac{2}{\sqrt{3}}\mathrm{Cl}_2(\pi / 3)$. -/
theorem pelissetto_vicari_eq_clausen :
    (3 * Real.sqrt Real.pi / 8) *
        (∑' n : ℕ, Real.Gamma (n + 1) * Real.digamma (n + 1) / Real.Gamma (n + 3 / 2) *
          (4 : ℝ) ^ (-(n : ℤ))) +
        (Real.pi * Real.sqrt 3 / 6) * (Real.eulerMascheroniConstant + Real.log 3) =
      (2 / Real.sqrt 3) * Real.multipleClausen [2] (Real.pi / 3) := by
  rw [hasSum_pelissetto_vicari.tsum_eq]
  have hsqrtpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsqrtpi]
  ring

/-- Pelissetto–Vicari relation in trigamma form:
$\frac{3\sqrt{\pi}}{8}\sum_{n=0}^\infty \frac{\Gamma(n+1)\psi(n+1)}{\Gamma(n+3/2)} 4^{-n} +
\frac{\pi\sqrt{3}}{6}(\gamma_E + \log 3) = \frac{1}{3}\psi'(1/3) - \frac{2\pi^2}{9}$. -/
theorem pelissetto_vicari_eq_polygamma :
    (3 * Real.sqrt Real.pi / 8) *
        (∑' n : ℕ, Real.Gamma (n + 1) * Real.digamma (n + 1) / Real.Gamma (n + 3 / 2) *
          (4 : ℝ) ^ (-(n : ℤ))) +
        (Real.pi * Real.sqrt 3 / 6) * (Real.eulerMascheroniConstant + Real.log 3) =
      (1 / 3 : ℝ) * Real.polygamma 1 (1 / 3) - 2 * Real.pi ^ 2 / 9 := by
  rw [pelissetto_vicari_eq_clausen, clausen_two_pi_div_three_eq_polygamma]
  have hsqrt3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  calc
    (2 / Real.sqrt 3) * ((1 / (2 * Real.sqrt 3)) * (Real.polygamma 1 (1 / 3) - 2 / 3 * Real.pi ^ 2))
        = (1 / (Real.sqrt 3 * Real.sqrt 3)) * (Real.polygamma 1 (1 / 3) - 2 / 3 * Real.pi ^ 2) := by
          field_simp [hsqrt3]
    _ = (1 / 3 : ℝ) * (Real.polygamma 1 (1 / 3) - 2 / 3 * Real.pi ^ 2) := by rw [hsq3]
    _ = (1 / 3 : ℝ) * Real.polygamma 1 (1 / 3) - 2 * Real.pi ^ 2 / 9 := by ring

/-- Combined equality chain linking ${}_3F_2(1/2, 1/2, 1/2; 3/2, 3/2 \mid 1/4)$, the
central-binomial sum, the inverse-binomial harmonic sum, and $\mathrm{Cl}_2(\pi / 3)$. -/
theorem ramanujan_clausen_pi_div_three_chain :
    Hypergeometric.generalized ![1 / 2, 1 / 2, 1 / 2] ![3 / 2, 3 / 2] (1 / 4 : ℝ) =
        (∑' k : ℕ, (Nat.centralBinom k : ℝ) * (4 : ℝ) ^ (-(2 * k : ℤ)) /
          (2 * (k : ℝ) + 1) ^ 2) ∧
      (∑' k : ℕ, (Nat.centralBinom k : ℝ) * (4 : ℝ) ^ (-(2 * k : ℤ)) /
          (2 * (k : ℝ) + 1) ^ 2) =
        (3 * Real.sqrt 3 / 8) *
          (∑' k : ℕ, (harmonic k : ℝ) / ((Nat.centralBinom k : ℝ) * (2 * (k : ℝ) + 1))) +
          (Real.pi / 4) * Real.log 3 ∧
      (3 * Real.sqrt 3 / 8) *
          (∑' k : ℕ, (harmonic k : ℝ) / ((Nat.centralBinom k : ℝ) * (2 * (k : ℝ) + 1))) +
          (Real.pi / 4) * Real.log 3 =
        Real.multipleClausen [2] (Real.pi / 3) := by
  have h1 : (∑' k : ℕ, (Nat.centralBinom k : ℝ) * (4 : ℝ) ^ (-(2 * k : ℤ)) /
        (2 * (k : ℝ) + 1) ^ 2) =
      Real.multipleClausen [2] (Real.pi / 3) := by
    have hcongr : (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) * (4 : ℝ) ^ (-(2 * k : ℤ)) /
          (2 * (k : ℝ) + 1) ^ 2) =
        fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / ((4 : ℝ) ^ (2 * k) * (2 * (k : ℝ) + 1) ^ 2) := by
      funext k
      rw [show (-(2 * k : ℤ)) = -(((2 * k : ℕ) : ℤ)) by push_cast; rfl, zpow_neg, zpow_natCast]
      have h4 : (4 : ℝ) ^ (2 * k) ≠ 0 := by positivity
      field_simp [h4]
    rw [hcongr, tsum_zucker_two_thirteen, ← clausen_two_pi_div_three_eq_zucker]
  have h2 : (3 * Real.sqrt 3 / 8) *
        (∑' k : ℕ, (harmonic k : ℝ) / ((Nat.centralBinom k : ℝ) * (2 * (k : ℝ) + 1))) +
        (Real.pi / 4) * Real.log 3 =
      Real.multipleClausen [2] (Real.pi / 3) := by
    rw [tsum_inv_centralBinom_harmonic]
    have hsqrt3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hsqrt3]
    ring
  refine ⟨?_, ?_, h2⟩
  · rw [threeF2_half_one_fourth_eq_clausen, h1]
  · rw [h1, h2]

end InverseBinomialHarmonic

/-! ### 3. Alternating Binomial Series, Odd Harmonic Numbers, and Ramanujan's $\pi^2 / 20$ Sum -/

section OddHarmonicAndPiSqDivTen

/-- Zucker's alternating central-binomial series (`HasSum` form):
$\sum_{k=0}^\infty \binom{2k}{k} \frac{(-1)^k}{2^{4k}(2k+1)^2} = \frac{\pi^2}{10}$. -/
theorem hasSum_zucker_three_nine :
    HasSum
      (fun k : ℕ ↦
        (Nat.centralBinom k : ℝ) * (-1 : ℝ) ^ k / ((2 : ℝ) ^ (4 * k) * (2 * (k : ℝ) + 1) ^ 2))
      (Real.pi ^ 2 / 10) := by
  have halt := hasSum_threeF2_half_alt_series (t := 1 / 2) (by norm_num)
  have h14 : -((1 / 2 : ℝ) ^ 2) = -(1 / 4 : ℝ) := by norm_num
  rw [h14, threeF2_half_neg_one_fourth_eq] at halt
  refine halt.congr_fun fun k ↦ ?_
  have h2k : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  rw [centralBinomHalf_eq_div_two_pow, one_div, inv_pow,
    show 4 * k = 2 * k + 2 * k by omega, pow_add]
  field_simp [h2k]

/-- Zucker's alternating central-binomial series (`tsum` form). -/
theorem tsum_zucker_three_nine :
    (∑' k : ℕ,
      (Nat.centralBinom k : ℝ) * (-1 : ℝ) ^ k / ((2 : ℝ) ^ (4 * k) * (2 * (k : ℝ) + 1) ^ 2)) =
      Real.pi ^ 2 / 10 :=
  hasSum_zucker_three_nine.tsum_eq

/-- Odd harmonic number $h_k = \sum_{j=0}^{k-1} \frac{1}{2j + 1} = \sum_{j=1}^k \frac{1}{2j - 1}$.
-/
@[expose] def oddHarmonicNum (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, 1 / (2 * (j : ℝ) + 1)

/-- Definitional unfolding of `oddHarmonicNum`. -/
theorem oddHarmonicNum_def (k : ℕ) :
    oddHarmonicNum k = ∑ j ∈ Finset.range k, 1 / (2 * (j : ℝ) + 1) :=
  rfl

/-- Base value `oddHarmonicNum 0 = 0`. -/
@[simp, grind =]
theorem oddHarmonicNum_zero : oddHarmonicNum 0 = 0 := by
  simp [oddHarmonicNum_def]

/-- Recurrence `oddHarmonicNum (k + 1) = oddHarmonicNum k + 1 / (2 * k + 1)`. -/
@[simp, grind =]
theorem oddHarmonicNum_succ (k : ℕ) :
    oddHarmonicNum (k + 1) = oddHarmonicNum k + 1 / (2 * (k : ℝ) + 1) := by
  rw [oddHarmonicNum_def, Finset.sum_range_succ, ← oddHarmonicNum_def]

/-- `Icc`-indexed form `oddHarmonicNum k = ∑ j ∈ Finset.Icc 1 k, 1 / (2 * j - 1)`. -/
theorem oddHarmonicNum_eq_sum_Icc (k : ℕ) :
    oddHarmonicNum k = ∑ j ∈ Finset.Icc 1 k, 1 / (2 * (j : ℝ) - 1) := by
  rw [oddHarmonicNum_def]
  refine Finset.sum_nbij (· + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Finset.mem_range.mp hj⟩)
    (fun _ _ _ _ h ↦ by dsimp only at h; omega)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by
      have h1 := (Finset.mem_Icc.mp hj).1; have h2 := (Finset.mem_Icc.mp hj).2; omega),
      by dsimp only; have h1 := (Finset.mem_Icc.mp hj).1; omega⟩)
    (fun j _ ↦ by push_cast; ring_nf)

/-- Expression of `oddHarmonicNum` via ordinary harmonic numbers:
$h_k = H_{2k} - \frac{1}{2} H_k$. -/
theorem oddHarmonicNum_eq_harmonic (k : ℕ) :
    oddHarmonicNum k = (harmonic (2 * k) : ℝ) - (1 / 2 : ℝ) * (harmonic k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [oddHarmonicNum_succ, ih, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      harmonic_succ (2 * k + 1), harmonic_succ (2 * k), harmonic_succ k]
    push_cast
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2k1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk, h2k1]
    ring

/-- Expression of `oddHarmonicNum` via the real digamma function:
$h_k = \frac{1}{2}(\psi(k + 1/2) - \psi(1/2))$. -/
theorem oddHarmonicNum_eq_digamma (k : ℕ) :
    oddHarmonicNum k = (1 / 2 : ℝ) * (Real.digamma ((k : ℝ) + 1 / 2) - Real.digamma (1 / 2)) := by
  have hrec := Real.digamma_apply_add_nat (x := (1 / 2 : ℝ))
    (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) k
  rw [add_comm (1 / 2 : ℝ) (k : ℝ)] at hrec
  rw [hrec, add_sub_cancel_left, oddHarmonicNum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hj]
  ring

/-- Ramanujan's odd-harmonic generating series
$f(x) = \sum_{k=0}^\infty \frac{h_{k+1} x^{2k+1}}{2k+1}$. -/
@[expose] def ramanujanOddHarmonicSum (x : ℝ) : ℝ :=
  ∑' k : ℕ, oddHarmonicNum (k + 1) * x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)

/-- Definitional unfolding of `ramanujanOddHarmonicSum`. -/
theorem ramanujanOddHarmonicSum_def (x : ℝ) :
    ramanujanOddHarmonicSum x =
      ∑' k : ℕ, oddHarmonicNum (k + 1) * x ^ (2 * k + 1) / (2 * (k : ℝ) + 1) :=
  rfl

private lemma oddHarmonicNum_le_natCast (k : ℕ) : oddHarmonicNum k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [oddHarmonicNum_succ]
    have hle : (1 : ℝ) / (2 * (k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    push_cast
    linarith

private lemma hasSum_artanh_of_abs_lt_one {t : ℝ} (ht : |t| < 1) :
    HasSum (fun j : ℕ ↦ t ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) (Real.artanh t) := by
  have htIcc : t ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [abs_lt] at ht
    exact ⟨ht.1.le, ht.2.le⟩
  have hlog := (Real.hasSum_log_sub_log_of_abs_lt_one ht).mul_left (1 / 2 : ℝ)
  have hrhs : (1 / 2 : ℝ) * (Real.log (1 + t) - Real.log (1 - t)) = Real.artanh t := by
    rw [Real.artanh_eq_half_log htIcc,
      Real.log_div (by linarith [abs_lt.mp ht]) (by linarith [abs_lt.mp ht])]
  rw [hrhs] at hlog
  refine hlog.congr_fun fun j ↦ ?_
  have hj : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hj]

private lemma hasSum_oddHarmonicNum_mul_pow {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ oddHarmonicNum (k + 1) * t ^ (2 * k + 1))
      (Real.artanh t / (1 - t ^ 2)) := by
  let s : ℝ := t ^ 2
  have hs_nn : 0 ≤ s := sq_nonneg t
  have hs_lt : s < 1 := by
    dsimp only [s]
    rw [← sq_abs]
    nlinarith [abs_nonneg t]
  let a : ℕ → ℝ := fun j ↦ s ^ j / (2 * (j : ℝ) + 1)
  let b : ℕ → ℝ := fun m ↦ s ^ m
  have ha_norm : Summable (fun j : ℕ ↦ ‖a j‖) := by
    refine (summable_geometric_of_lt_one hs_nn hs_lt).of_nonneg_of_le
      (fun j ↦ norm_nonneg _) (fun j ↦ ?_)
    dsimp only [a]
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hs_nn j) (by positivity))]
    exact div_le_self (pow_nonneg hs_nn j) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hb_norm : Summable (fun m : ℕ ↦ ‖b m‖) := by
    refine (summable_geometric_of_lt_one hs_nn hs_lt).congr fun m ↦ ?_
    dsimp only [b]
    exact (Real.norm_of_nonneg (pow_nonneg hs_nn m)).symm
  have hprod := (hasSum_sum_range_mul_of_summable_norm ha_norm hb_norm).mul_left t
  have hb_sum : HasSum b ((1 - s)⁻¹) := hasSum_geometric_of_lt_one hs_nn hs_lt
  have ha_mul : HasSum (fun j : ℕ ↦ t * a j) (Real.artanh t) := by
    refine (hasSum_artanh_of_abs_lt_one ht).congr_fun fun j ↦ ?_
    dsimp only [a, s]
    rw [← pow_mul, mul_comm 2 j]
    ring
  rw [hb_sum.tsum_eq, ← mul_assoc, ← tsum_mul_left, ha_mul.tsum_eq, ← div_eq_mul_inv] at hprod
  refine hprod.congr_fun fun k ↦ ?_
  rw [oddHarmonicNum_def, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : s ^ j * s ^ (k - j) = t ^ (2 * k) := by
    dsimp only [s]
    rw [← pow_add, show j + (k - j) = k by omega, ← pow_mul]
  dsimp only [a, b]
  rw [show t * (s ^ j / (2 * (j : ℝ) + 1) * s ^ (k - j)) =
      t * (s ^ j * s ^ (k - j)) / (2 * (j : ℝ) + 1) by ring, hpow, pow_succ']
  ring

private lemma intervalIntegrable_artanh_div_mul_one_sub_sq :
    IntervalIntegrable (fun t : ℝ ↦ Real.artanh t / (t * (1 - t ^ 2))) volume 0
      (1 / Real.sqrt 5) := by
  let r : ℝ := 1 / Real.sqrt 5
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    dsimp only [r]
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr_pos.le]
  have hart_cont : ContinuousOn Real.artanh (Set.Ioc 0 r) := by
    refine ContinuousOn.congr (f := fun t : ℝ ↦ 1 / 2 * Real.log ((1 + t) / (1 - t))) ?_
      (fun t ht ↦ Real.artanh_eq_half_log ⟨by linarith [ht.1], ht.2.trans hr_lt.le⟩)
    refine continuousOn_const.mul (ContinuousOn.log (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun t ht ↦ by linarith [ht.2, hr_lt]) fun t ht ↦ ?_)
    exact (div_pos (by linarith [ht.1]) (by linarith [ht.2, hr_lt])).ne'
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.artanh t / (t * (1 - t ^ 2))) (Set.Ioc 0 r) := by
    refine hart_cont.div (by fun_prop) fun t ht ↦ ?_
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hr_lt]
    exact mul_ne_zero ht.1.ne' h1t.ne'
  have hderiv_art : ∀ x ∈ Set.Icc (0 : ℝ) r,
      HasDerivAt (fun y : ℝ ↦ 1 / 2 * Real.log ((1 + y) / (1 - y))) (1 / (1 - x ^ 2)) x := by
    intro x hx
    have h1x_pos : 0 < 1 + x := by linarith [hx.1]
    have h1mx_pos : 0 < 1 - x := by linarith [hx.2, hr_lt]
    have hquot : HasDerivAt (fun y : ℝ ↦ (1 + y) / (1 - y)) (2 / (1 - x) ^ 2) x := by
      have h := ((hasDerivAt_id x).const_add (1 : ℝ)).div
        ((hasDerivAt_id x).const_sub (1 : ℝ)) h1mx_pos.ne'
      refine h.congr_deriv ?_
      field_simp [h1mx_pos.ne']
      dsimp only [id_eq]
      ring
    have hlog := (hquot.log (div_pos h1x_pos h1mx_pos).ne').const_mul (1 / 2 : ℝ)
    refine hlog.congr_deriv ?_
    have h1x_ne : 1 + x ≠ 0 := h1x_pos.ne'
    have h1mx_ne : 1 - x ≠ 0 := h1mx_pos.ne'
    rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring]
    field_simp [h1x_ne, h1mx_ne]
  refine IntegrableOn.of_bound measure_Ioc_lt_top (hcont.aestronglyMeasurable measurableSet_Ioc)
    ((1 - r ^ 2) ^ (-2 : ℤ)) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with t ht
  have hcont_sub : ContinuousOn (fun y : ℝ ↦ 1 / 2 * Real.log ((1 + y) / (1 - y)))
      (Set.Icc 0 t) := by
    refine continuousOn_const.mul (ContinuousOn.log (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun y hy ↦ by linarith [hy.2, ht.2, hr_lt]) fun y hy ↦ ?_)
    exact (div_pos (by linarith [hy.1]) (by linarith [hy.2, ht.2, hr_lt])).ne'
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun y : ℝ ↦ 1 / 2 * Real.log ((1 + y) / (1 - y))) (fun y : ℝ ↦ 1 / (1 - y ^ 2))
    ht.1 hcont_sub (fun y hy ↦ hderiv_art y ⟨hy.1.le, hy.2.le.trans ht.2⟩)
  have h0 : 1 / 2 * Real.log ((1 + (0 : ℝ)) / (1 - 0)) = 0 := by norm_num
  rw [h0, sub_zero, sub_zero, eq_div_iff ht.1.ne'] at hslope
  have hart_eq : Real.artanh t = (1 / (1 - c ^ 2)) * t := by
    rw [Real.artanh_eq_half_log ⟨by linarith [ht.1], ht.2.trans hr_lt.le⟩]
    exact hslope.symm
  have hc_lt : c ≤ r := hc.2.le.trans ht.2
  have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr_pos, hr_lt]
  have h1c_ge : 1 - r ^ 2 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc_lt]
  have h1t_ge : 1 - r ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hnn : 0 ≤ Real.artanh t / (t * (1 - t ^ 2)) :=
    div_nonneg (Real.artanh_nonneg ht.1.le) (mul_nonneg ht.1.le (by linarith))
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, hart_eq,
    show (1 / (1 - c ^ 2)) * t / (t * (1 - t ^ 2)) = 1 / ((1 - c ^ 2) * (1 - t ^ 2)) by
      field_simp [ht.1.ne', h1c_ge.trans_lt' h1r_pos |>.ne', h1t_ge.trans_lt' h1r_pos |>.ne']]
  rw [zpow_neg, show ((1 - r ^ 2) ^ (2 : ℤ))⁻¹ = 1 / (1 - r ^ 2) ^ 2 by norm_cast; rw [one_div]]
  exact one_div_le_one_div_of_le (sq_pos_of_pos h1r_pos) (by
    rw [sq]
    exact mul_le_mul h1c_ge h1t_ge h1r_pos.le (by linarith))

private noncomputable def artanhAntideriv (u : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (Real.log u) ^ 2 - 2 * (TauCeti.Polylog.polylog 2 ((1 - u : ℝ) : ℂ)).re

private lemma hasDerivAt_artanhAntideriv {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt artanhAntideriv (-Real.log u * ((1 + u) / (u * (1 - u)))) u := by
  have hu_ne : u ≠ 0 := hu0.ne'
  have h1u_pos : 0 < 1 - u := by linarith
  have h1u_ne : 1 - u ≠ 0 := h1u_pos.ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * (Real.log x) ^ 2)
      (-(1 / 2 : ℝ) * (2 * Real.log u ^ (2 - 1) * u⁻¹)) u :=
    ((Real.hasDerivAt_log hu_ne).pow 2).const_mul (-(1 / 2 : ℝ))
  have hw_slit : 1 - ((1 - u : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Or.inl (by simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith)
  have hw_ne : ((1 - u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1u_ne
  have hd_w : HasDerivAt (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ)) (-1 : ℂ) u := by
    simpa using ((hasDerivAt_id u).const_sub (1 : ℝ)).ofReal_comp
  have hp_w : HasDerivAt (fun x : ℝ ↦ TauCeti.Polylog.polylog 2 ((1 - x : ℝ) : ℂ))
      ((-Complex.log (1 - ((1 - u : ℝ) : ℂ)) / ((1 - u : ℝ) : ℂ)) * (-1 : ℂ)) u := by
    have h := ((TauCeti.Polylog.hasDerivAt_polylog_two hw_slit hw_ne).hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt u hd_w
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using h
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * (TauCeti.Polylog.polylog 2 ((1 - x : ℝ) : ℂ)).re)
      (2 * ((-Complex.log (1 - ((1 - u : ℝ) : ℂ)) / ((1 - u : ℝ) : ℂ)) * (-1 : ℂ)).re) u :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hp_w).const_mul 2
  refine (h1.sub h2).congr_deriv ?_
  have hr2 : ((-Complex.log (1 - ((1 - u : ℝ) : ℂ)) / ((1 - u : ℝ) : ℂ)) * (-1 : ℂ)).re =
      Real.log u / (1 - u) := by
    rw [show 1 - ((1 - u : ℝ) : ℂ) = (u : ℂ) by push_cast; ring, ← Complex.ofReal_log hu0.le]
    have hrew : (-((Real.log u : ℝ) : ℂ) / ((1 - u : ℝ) : ℂ)) * (-1 : ℂ) =
        ((Real.log u / (1 - u) : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr h1u_ne]
    rw [hrew, Complex.ofReal_re]
  rw [hr2]
  field_simp [hu_ne, h1u_ne]
  ring

private lemma hasDerivAt_neg_quarter_artanhAntideriv_comp {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun x : ℝ ↦ -(1 / 4 : ℝ) * artanhAntideriv ((1 - x) / (1 + x)))
      (Real.artanh t / (t * (1 - t ^ 2))) t := by
  let ψ : ℝ → ℝ := fun x ↦ (1 - x) / (1 + x)
  have h1pt_pos : 0 < 1 + t := by linarith
  have h1mt_pos : 0 < 1 - t := by linarith
  have hu0 : 0 < ψ t := div_pos h1mt_pos h1pt_pos
  have hu1 : ψ t < 1 := by
    dsimp only [ψ]
    rw [div_lt_one h1pt_pos]
    linarith
  have hψ_deriv : HasDerivAt ψ (-2 / (1 + t) ^ 2) t := by
    have h := ((hasDerivAt_id t).const_sub (1 : ℝ)).div
      ((hasDerivAt_id t).const_add (1 : ℝ)) h1pt_pos.ne'
    refine h.congr_deriv ?_
    field_simp [h1pt_pos.ne']
    dsimp only [id_eq]
    ring
  have hd := ((hasDerivAt_artanhAntideriv hu0 hu1).comp t hψ_deriv).const_mul (-(1 / 4 : ℝ))
  refine hd.congr_deriv ?_
  have hart : -Real.log (ψ t) = 2 * Real.artanh t := by
    dsimp only [ψ]
    rw [Real.artanh_eq_half_log ⟨by linarith, ht1.le⟩, ← Real.log_inv,
      inv_div]
    ring
  have h1mu : 1 - ψ t ≠ 0 := by linarith
  have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  dsimp only [ψ] at hart ⊢
  rw [hart]
  field_simp [ht0.ne', h1pt_pos.ne', h1mt_pos.ne', h1mu, h1mt2]
  ring

private lemma continuousAt_artanhAntideriv_one : ContinuousAt artanhAntideriv 1 := by
  have h1 : ContinuousAt (fun u : ℝ ↦ -(1 / 2 : ℝ) * (Real.log u) ^ 2) 1 :=
    continuousAt_const.mul ((Real.continuousAt_log one_ne_zero).pow 2)
  have h2 : ContinuousAt (fun u : ℝ ↦ 2 * (TauCeti.Polylog.polylog 2 ((1 - u : ℝ) : ℂ)).re) 1 := by
    have hp0 : ContinuousAt (TauCeti.Polylog.polylog 2) 0 :=
      TauCeti.Polylog.continuousOn_polylog_two_closedBall.continuousAt
        (Metric.closedBall_mem_nhds 0 zero_lt_one)
    have hcomp : ContinuousAt (fun u : ℝ ↦ TauCeti.Polylog.polylog 2 ((1 - u : ℝ) : ℂ)) 1 := by
      have hp' : ContinuousAt (TauCeti.Polylog.polylog 2) ((1 - (1 : ℝ) : ℝ) : ℂ) := by
        simpa using hp0
      exact ContinuousAt.comp (f := fun u : ℝ ↦ ((1 - u : ℝ) : ℂ))
        (g := TauCeti.Polylog.polylog 2) hp' (by fun_prop)
    exact continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hcomp)
  exact h1.sub h2

private lemma artanhAntideriv_one : artanhAntideriv 1 = 0 := by
  simp [artanhAntideriv]

private lemma one_sub_div_one_add_inv_sqrt_five :
    (1 - 1 / Real.sqrt 5) / (1 + 1 / Real.sqrt 5) = Real.goldenRatio⁻¹ ^ 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5 : Real.sqrt 5 ≠ 0 := by positivity
  have h1p : 1 + 1 / Real.sqrt 5 ≠ 0 := by positivity
  have hinv : Real.goldenRatio⁻¹ = (Real.sqrt 5 - 1) / 2 := by
    rw [Real.inv_goldenRatio, Real.goldenConj]
    ring
  rw [hinv]
  field_simp [hsqrt5, h1p]
  nlinarith [h5]

private lemma artanhAntideriv_inv_goldenRatio_sq :
    artanhAntideriv (Real.goldenRatio⁻¹ ^ 2) = -(Real.pi ^ 2 / 5) := by
  dsimp only [artanhAntideriv]
  have hinv_sq : Real.goldenRatio⁻¹ ^ 2 + Real.goldenRatio⁻¹ = 1 := by
    rw [Real.inv_goldenRatio, Real.goldenConj]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * h5
  have hsub : 1 - Real.goldenRatio⁻¹ ^ 2 = Real.goldenRatio⁻¹ := by linarith
  rw [hsub, Real.log_pow, Real.log_inv, Nat.cast_ofNat, polylog_two_inv_goldenRatio,
    Complex.ofReal_re]
  ring

private lemma integral_artanh_div_mul_one_sub_sq :
    ∫ t in (0 : ℝ)..(1 / Real.sqrt 5), Real.artanh t / (t * (1 - t ^ 2)) = Real.pi ^ 2 / 20 := by
  let r : ℝ := 1 / Real.sqrt 5
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    dsimp only [r]
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num)), ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have h_lhs : Tendsto (fun ε : ℝ ↦ ∫ t in ε..r, Real.artanh t / (t * (1 - t ^ 2)))
      (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..r, Real.artanh t / (t * (1 - t ^ 2)))) := by
    have hcont : ContinuousOn (fun ε : ℝ ↦ ∫ t in ε..r, Real.artanh t / (t * (1 - t ^ 2)))
        (Set.uIcc 0 r) := by
      have hprim := (intervalIntegral.continuousOn_primitive_interval'
        intervalIntegrable_artanh_div_mul_one_sub_sq
        (Set.right_mem_uIcc (a := (0 : ℝ)) (b := r))).neg
      exact hprim.congr fun ε _ ↦ by
        dsimp only [Pi.neg_apply]
        exact intervalIntegral.integral_symm r ε
    have hcw := hcont 0 (Set.left_mem_uIcc (a := (0 : ℝ)) (b := r))
    rw [Set.uIcc_of_le hr_pos.le] at hcw
    have ht_zero : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝[Set.Icc 0 r] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε using ⟨hε.1.le, hε.2.le⟩
    exact hcw.tendsto.comp ht_zero
  have h_rhs : Tendsto (fun ε : ℝ ↦ ∫ t in ε..r, Real.artanh t / (t * (1 - t ^ 2)))
      (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 20)) := by
    have hlim_ψ : Tendsto (fun ε : ℝ ↦ (1 - ε) / (1 + ε)) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ (1 - ε) / (1 + ε)) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_F : Tendsto
        (fun ε : ℝ ↦ -(1 / 4 : ℝ) * artanhAntideriv (Real.goldenRatio⁻¹ ^ 2) -
          -(1 / 4 : ℝ) * artanhAntideriv ((1 - ε) / (1 + ε)))
        (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 20)) := by
      have ht := ((continuousAt_artanhAntideriv_one.tendsto.comp hlim_ψ).const_mul
        (-(1 / 4 : ℝ))).const_sub (-(1 / 4 : ℝ) * artanhAntideriv (Real.goldenRatio⁻¹ ^ 2))
      have hlim_eq : -(1 / 4 : ℝ) * -(Real.pi ^ 2 / 5) - -(1 / 4 : ℝ) * 0 =
          Real.pi ^ 2 / 20 := by ring
      rw [artanhAntideriv_inv_goldenRatio_sq, artanhAntideriv_one, hlim_eq] at ht
      refine ht.congr fun ε ↦ ?_
      dsimp only [Function.comp_apply]
      rw [artanhAntideriv_inv_goldenRatio_sq]
    refine hlim_F.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε
    have hderiv : ∀ t ∈ Set.uIcc ε r,
        HasDerivAt (fun x : ℝ ↦ -(1 / 4 : ℝ) * artanhAntideriv ((1 - x) / (1 + x)))
          (Real.artanh t / (t * (1 - t ^ 2))) t := by
      intro t ht
      rw [Set.uIcc_of_le hε.2.le] at ht
      exact hasDerivAt_neg_quarter_artanhAntideriv_comp
        (hε.1.trans_le ht.1) (ht.2.trans_lt hr_lt)
    have hint : IntervalIntegrable (fun t : ℝ ↦ Real.artanh t / (t * (1 - t ^ 2)))
        volume ε r :=
      intervalIntegrable_artanh_div_mul_one_sub_sq.mono_set (by
        rw [Set.uIcc_of_le hr_pos.le, Set.uIcc_of_le hε.2.le]
        exact Set.Icc_subset_Icc hε.1.le le_rfl)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [show (1 - r) / (1 + r) = Real.goldenRatio⁻¹ ^ 2 from
      one_sub_div_one_add_inv_sqrt_five] at hftc
    exact hftc.symm
  exact tendsto_nhds_unique h_lhs h_rhs

/-- Evaluation of Ramanujan's odd-harmonic series at $1 / \sqrt{5}$ (`HasSum` form):
$\sum_{k=0}^\infty \frac{h_{k+1}}{2k+1} \left(\frac{1}{\sqrt{5}}\right)^{2k+1} =
\frac{\pi^2}{20}$. -/
theorem hasSum_ramanujanOddHarmonicSum_inv_sqrt_five :
    HasSum
      (fun k : ℕ ↦ oddHarmonicNum (k + 1) * (1 / Real.sqrt 5) ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
      (Real.pi ^ 2 / 20) := by
  let r : ℝ := 1 / Real.sqrt 5
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 := by
    dsimp only [r]
    rw [div_le_one (Real.sqrt_pos.mpr (by norm_num)), ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  let G : ℕ → ℝ → ℝ := fun k t ↦ oddHarmonicNum (k + 1) * t ^ (2 * k)
  have hG_int : ∀ k : ℕ, Integrable (G k) (volume.restrict (Set.Ioc 0 r)) := fun k ↦
    (continuous_const.mul (continuous_pow (2 * k))).integrableOn_Ioc
  have hodd_nn : ∀ k : ℕ, 0 ≤ oddHarmonicNum k := fun k ↦ by
    rw [oddHarmonicNum_def]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hnorm_eq : ∀ k : ℕ,
      ∫ t in Set.Ioc (0 : ℝ) r, ‖G k t‖ =
        oddHarmonicNum (k + 1) * r ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
    intro k
    have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) r, ‖G k t‖ = G k t := fun t _ ↦
      Real.norm_of_nonneg (mul_nonneg (hodd_nn (k + 1)) ((even_two_mul k).pow_nonneg t))
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le hr_pos.le]
    dsimp only [G]
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    ring
  have hsum_norm : Summable (fun k : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) r, ‖G k t‖) := by
    simp_rw [hnorm_eq]
    have hmaj : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * (1 / 5 : ℝ) ^ k) := by
      have hk := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 5 : ℝ))
        (by norm_num)).summable
      have h1 := summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 5 : ℝ) < 1)
      simpa [add_mul, one_mul] using hk.add h1
    refine hmaj.of_nonneg_of_le (fun k ↦ div_nonneg (mul_nonneg (hodd_nn (k + 1))
      (pow_nonneg hr_pos.le _)) (by positivity)) (fun k ↦ ?_)
    have hoh : oddHarmonicNum (k + 1) ≤ (k : ℝ) + 1 := by
      simpa [Nat.cast_add, Nat.cast_one] using oddHarmonicNum_le_natCast (k + 1)
    have hpow : r ^ (2 * k + 1) ≤ (1 / 5 : ℝ) ^ k := by
      have hr2 : r ^ 2 = 1 / 5 := by
        dsimp only [r]
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      rw [pow_succ, pow_mul, hr2]
      exact mul_le_of_le_one_right (by positivity) hr_le
    have hden : 1 ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      oddHarmonicNum (k + 1) * r ^ (2 * k + 1) / (2 * (k : ℝ) + 1)
          ≤ ((k : ℝ) + 1) * (1 / 5 : ℝ) ^ k / 1 :=
            div_le_div₀ (by positivity) (mul_le_mul hoh hpow (pow_nonneg hr_pos.le _)
              (by positivity)) zero_lt_one hden
      _ = ((k : ℝ) + 1) * (1 / 5 : ℝ) ^ k := by ring
  have hint_eq : ∀ k : ℕ,
      ∫ t in Set.Ioc (0 : ℝ) r, G k t =
        oddHarmonicNum (k + 1) * r ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
    intro k
    have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) r, ‖G k t‖ = G k t := fun t _ ↦
      Real.norm_of_nonneg (mul_nonneg (hodd_nn (k + 1)) ((even_two_mul k).pow_nonneg t))
    rw [← setIntegral_congr_fun measurableSet_Ioc hcongr, hnorm_eq k]
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hG_int hsum_norm
  simp_rw [hint_eq] at hsum_int
  have htsum : ∫ t in Set.Ioc (0 : ℝ) r, ∑' k : ℕ, G k t = Real.pi ^ 2 / 20 := by
    rw [← integral_artanh_div_mul_one_sub_sq, ← intervalIntegral.integral_of_le hr_pos.le]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [Set.uIoc_of_le hr_pos.le] at ht
    have ht_lt : r < 1 := by
      dsimp only [r]
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num)), ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have ht_abs : |t| < 1 := by
      rw [abs_of_pos ht.1]
      exact ht.2.trans_lt ht_lt
    have hdiv := (hasSum_oddHarmonicNum_mul_pow ht_abs).div_const t
    have heq : (fun k : ℕ ↦ oddHarmonicNum (k + 1) * t ^ (2 * k + 1) / t) =
        fun k : ℕ ↦ G k t := by
      funext k
      dsimp only [G]
      rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ ht.1.ne']
    rw [heq] at hdiv
    rw [hdiv.tsum_eq]
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, ht_lt]
    field_simp [ht.1.ne', h1t2]
  rwa [htsum] at hsum_int

/-- Evaluation of Ramanujan's odd-harmonic series at $1 / \sqrt{5}$:
$f(1 / \sqrt{5}) = \pi^2 / 20$. -/
theorem ramanujanOddHarmonicSum_inv_sqrt_five :
    ramanujanOddHarmonicSum (1 / Real.sqrt 5) = Real.pi ^ 2 / 20 :=
  hasSum_ramanujanOddHarmonicSum_inv_sqrt_five.tsum_eq

/-- Combined equality chain linking ${}_3F_2(1/2, 1/2, 1/2; 3/2, 3/2 \mid -1/4)$, the
alternating central-binomial series, the scaled odd-harmonic series, and $\pi^2 / 10$. -/
theorem ramanujan_pi_sq_div_ten_chain :
    Hypergeometric.generalized ![1 / 2, 1 / 2, 1 / 2] ![3 / 2, 3 / 2] (-(1 / 4 : ℝ)) =
        (∑' k : ℕ, (Nat.centralBinom k : ℝ) * (-16 : ℝ) ^ (-(k : ℤ)) /
          (2 * (k : ℝ) + 1) ^ 2) ∧
      (∑' k : ℕ, (Nat.centralBinom k : ℝ) * (-16 : ℝ) ^ (-(k : ℤ)) /
          (2 * (k : ℝ) + 1) ^ 2) =
        2 * ∑' k : ℕ, oddHarmonicNum (k + 1) * (5 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) + 1 / 2) /
          (2 * (k : ℝ) + 1) ∧
      2 * (∑' k : ℕ, oddHarmonicNum (k + 1) * (5 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) + 1 / 2) /
          (2 * (k : ℝ) + 1)) =
        Real.pi ^ 2 / 10 := by
  have h1 : (∑' k : ℕ, (Nat.centralBinom k : ℝ) * (-16 : ℝ) ^ (-(k : ℤ)) /
        (2 * (k : ℝ) + 1) ^ 2) =
      Real.pi ^ 2 / 10 := by
    have hcongr : (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) * (-16 : ℝ) ^ (-(k : ℤ)) /
          (2 * (k : ℝ) + 1) ^ 2) =
        fun k : ℕ ↦ (Nat.centralBinom k : ℝ) * (-1 : ℝ) ^ k /
          ((2 : ℝ) ^ (4 * k) * (2 * (k : ℝ) + 1) ^ 2) := by
      funext k
      have hk_sq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      have h24 : (2 : ℝ) ^ (4 * k) ≠ 0 := by positivity
      have h2k1 : (2 * (k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      rw [zpow_neg, zpow_natCast, show (-16 : ℝ) = (-1 : ℝ) * (2 : ℝ) ^ 4 by norm_num,
        mul_pow, ← pow_mul, mul_inv]
      have hinv : ((-1 : ℝ) ^ k)⁻¹ = (-1 : ℝ) ^ k := inv_eq_of_mul_eq_one_right hk_sq
      rw [hinv]
      field_simp [h24, h2k1]
    rw [hcongr, tsum_zucker_three_nine]
  have h2 : 2 * (∑' k : ℕ, oddHarmonicNum (k + 1) * (5 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) + 1 / 2) /
        (2 * (k : ℝ) + 1)) =
      Real.pi ^ 2 / 10 := by
    have hcongr : (fun k : ℕ ↦ oddHarmonicNum (k + 1) * (5 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) + 1 / 2) /
          (2 * (k : ℝ) + 1)) =
        fun k : ℕ ↦ oddHarmonicNum (k + 1) * (1 / Real.sqrt 5) ^ (2 * k + 1) /
          (2 * (k : ℝ) + 1) := by
      funext k
      congr 1
      congr 1
      have h5 : (0 : ℝ) < 5 := by norm_num
      have hr : 1 / Real.sqrt 5 = (5 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg h5.le]
      rw [hr, ← Real.rpow_natCast ((5 : ℝ) ^ (-(1 / 2 : ℝ))) (2 * k + 1), ← Real.rpow_mul h5.le]
      congr 1
      push_cast
      ring
    rw [hcongr, ← ramanujanOddHarmonicSum_def, ramanujanOddHarmonicSum_inv_sqrt_five]
    ring
  refine ⟨?_, ?_, h2⟩
  · rw [threeF2_half_neg_one_fourth_eq, h1]
  · rw [h1, h2]

end OddHarmonicAndPiSqDivTen

end Papers.arxiv_2303_07664

end
