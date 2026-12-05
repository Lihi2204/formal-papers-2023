module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran and K Vishnu Namboothiri,
   "Some asymptotic formulae involving Cohen-Ramanujan expansions", arXiv:2303.09363 (v1),
   https://arxiv.org/abs/2303.09363. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Basic
public import PaperLib.NumberTheory.Harmonic.EulerConstant
public import PaperLib.NumberTheory.Harmonic.LogarithmicBound
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Field

/-!
# Background Asymptotics, Euler Products, and Exponential Sum Bounds (`arXiv:2303.09363v1`)

Analytic and number-theoretic background supporting the formalization of
Arya Chandran and K Vishnu Namboothiri, *Asymptotic formulas involving Cohen-Ramanujan expansions*
(`main.tex`, `arXiv:2303.09363v1`):

1. **Arithmetic mean value and asymptotic equivalence**: defines
   `Papers.arxiv_2303_09363.ArithMeanValue`, proves its equivalence with the real-variable limit
   (`Papers.arxiv_2303_09363.arithMeanValue_iff_tendsto_real`) and the little-$o$ remainder
   estimate (`Papers.arxiv_2303_09363.arithMeanValue_iff_isLittleO`), and derives asymptotic
   equivalence `∑_{n=1}^N f(n) ~ N L` when `L ≠ 0`
   (`Papers.arxiv_2303_09363.isEquivalent_of_arithMeanValue`).
2. **Harmonic asymptotic expansion**: establishes the explicit $2/x$ bound and $O(1/x)$ asymptotic
   for `∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / n - Real.log x - Real.eulerMascheroniConstant`
   (`Papers.arxiv_2303_09363.abs_sum_Icc_one_div_natFloor_sub_log_le`,
   `Papers.arxiv_2303_09363.sum_Icc_one_div_natFloor_sub_log_isBigO`), alongside the logarithmic
   upper bound `Real.sum_Icc_one_div_le_one_add_log` from
   `PaperLib.NumberTheory.Harmonic.LogarithmicBound`.
3. **Riemann zeta Euler product and $z = 1$ divergence**: states the Euler product and Dirichlet
   series convergence for $\mathrm{Re}(z) > 1$
   (`Papers.arxiv_2303_09363.riemannZeta_eulerProduct_of_one_lt_re`,
   `Papers.arxiv_2303_09363.summable_nat_cpow_neg_of_one_lt_re`,
   `Papers.arxiv_2303_09363.summable_norm_nat_cpow_neg_of_one_lt_re`,
   `Papers.arxiv_2303_09363.tsum_nat_cpow_neg_of_one_lt_re`), together with divergence of both
   the harmonic series and the Euler product at $z = 1$
   (`Papers.arxiv_2303_09363.not_summable_one_div_natCast_complex`,
   `Papers.arxiv_2303_09363.not_multipliable_riemannZeta_eulerProduct_one`,
   `Papers.arxiv_2303_09363.not_tendsto_prod_primesBelow_eulerProduct_one`).
4. **Korobov linear exponential sum bound**: proves the sharp bound
   `‖∑ k ∈ Finset.Ioc q (q + p), e(k α)‖ ≤ min p (1 / (2 ‖α‖))`
   (`Papers.arxiv_2303_09363.norm_sum_Ioc_stdExp_le_min`) and its `Finset.Icc 1 N`
   specialization (`Papers.arxiv_2303_09363.norm_sum_Icc_stdExp_le_inv_two_distInt`).
5. **Real $p$-series and real zeta helpers**: proves real $p$-series summability
   (`Papers.arxiv_2303_09363.summable_one_div_rpow_of_one_lt`), real-argument series
   representation and positivity of `riemannZeta`
   (`Papers.arxiv_2303_09363.riemannZeta_ofReal_eq_ofReal_tsum`,
   `Papers.arxiv_2303_09363.riemannZeta_ofReal_eq_tsum`,
   `Papers.arxiv_2303_09363.riemannZeta_ofReal_im_eq_zero`,
   `Papers.arxiv_2303_09363.riemannZeta_ofReal_re_pos`,
   `Papers.arxiv_2303_09363.one_lt_riemannZeta_re_of_one_lt`), and the real Euler product
   (`Papers.arxiv_2303_09363.hasProd_riemannZeta_eulerProduct`,
   `Papers.arxiv_2303_09363.tprod_riemannZeta_eulerProduct`).
6. **Elementary Section 2 recalls**: recalls generalized gcd, Klee totient, Jordan totient, and
   divisor-counting identities from `PaperLib.NumberTheory.CohenRamanujan.Basic`
   (`Papers.arxiv_2303_09363.genGcd_pow_mul_lcm`,
   `Papers.arxiv_2303_09363.kleeTotient_pow_eq_jordanTotient`,
   `Papers.arxiv_2303_09363.sum_divisors_kleeTotient_pow`,
   `Papers.arxiv_2303_09363.card_Icc_dvd_and_dvd`,
   `Papers.arxiv_2303_09363.card_Icc_add_dvd_and_dvd_le`,
   `Papers.arxiv_2303_09363.card_divisors_filter_dvd`).

## Main declarations

- `Papers.arxiv_2303_09363.ArithMeanValue`, `Papers.arxiv_2303_09363.arithMeanValue_def`,
  `Papers.arxiv_2303_09363.arithMeanValue_iff`,
  `Papers.arxiv_2303_09363.arithMeanValue_iff_tendsto_real`,
  `Papers.arxiv_2303_09363.arithMeanValue_iff_isLittleO`,
  `Papers.arxiv_2303_09363.isEquivalent_of_arithMeanValue`: arithmetic mean value and
  asymptotic equivalence bridge.
- `Papers.arxiv_2303_09363.abs_sum_Icc_one_div_natFloor_sub_log_le`,
  `Papers.arxiv_2303_09363.sum_Icc_one_div_natFloor_sub_log_isBigO`: harmonic sum asymptotic
  expansion with explicit $2/x$ bound.
- `Papers.arxiv_2303_09363.riemannZeta_eulerProduct_of_one_lt_re`,
  `Papers.arxiv_2303_09363.summable_nat_cpow_neg_of_one_lt_re`,
  `Papers.arxiv_2303_09363.summable_norm_nat_cpow_neg_of_one_lt_re`,
  `Papers.arxiv_2303_09363.tsum_nat_cpow_neg_of_one_lt_re`,
  `Papers.arxiv_2303_09363.not_summable_one_div_natCast_complex`,
  `Papers.arxiv_2303_09363.not_multipliable_riemannZeta_eulerProduct_one`,
  `Papers.arxiv_2303_09363.not_tendsto_prod_primesBelow_eulerProduct_one`: Riemann zeta Euler
  product on $\mathrm{Re}(z) > 1$ and divergence at $z = 1$.
- `Papers.arxiv_2303_09363.norm_sum_Ioc_stdExp_le_min`,
  `Papers.arxiv_2303_09363.norm_sum_Icc_stdExp_le_inv_two_distInt`: Korobov exponential sum
  bound and `[1, N]` specialization.
- `Papers.arxiv_2303_09363.summable_one_div_rpow_of_one_lt`,
  `Papers.arxiv_2303_09363.riemannZeta_ofReal_eq_ofReal_tsum`,
  `Papers.arxiv_2303_09363.riemannZeta_ofReal_eq_tsum`,
  `Papers.arxiv_2303_09363.riemannZeta_ofReal_im_eq_zero`,
  `Papers.arxiv_2303_09363.riemannZeta_ofReal_re_pos`,
  `Papers.arxiv_2303_09363.one_lt_riemannZeta_re_of_one_lt`,
  `Papers.arxiv_2303_09363.hasProd_riemannZeta_eulerProduct`,
  `Papers.arxiv_2303_09363.tprod_riemannZeta_eulerProduct`: real $p$-series, real Euler
  product, and real-argument Riemann zeta positivity helpers.
- `Papers.arxiv_2303_09363.genGcd_pow_mul_lcm`,
  `Papers.arxiv_2303_09363.kleeTotient_pow_eq_jordanTotient`,
  `Papers.arxiv_2303_09363.sum_divisors_kleeTotient_pow`,
  `Papers.arxiv_2303_09363.card_Icc_dvd_and_dvd`,
  `Papers.arxiv_2303_09363.card_Icc_add_dvd_and_dvd_le`,
  `Papers.arxiv_2303_09363.card_divisors_filter_dvd`: elementary Section 2 recalls from
  `PaperLib.NumberTheory.CohenRamanujan.Basic`.

## Source correspondence

- `main.tex`, Section 2 (mean value $M(f)$, line 169):
  `Papers.arxiv_2303_09363.ArithMeanValue`,
  `Papers.arxiv_2303_09363.arithMeanValue_iff_tendsto_real`,
  `Papers.arxiv_2303_09363.arithMeanValue_iff_isLittleO`,
  `Papers.arxiv_2303_09363.isEquivalent_of_arithMeanValue`.
- `main.tex`, Section 2 (generalized gcd, Klee totient, and
  divisor counting recalls): `Papers.arxiv_2303_09363.genGcd_pow_mul_lcm`,
  `Papers.arxiv_2303_09363.kleeTotient_pow_eq_jordanTotient`,
  `Papers.arxiv_2303_09363.sum_divisors_kleeTotient_pow`,
  `Papers.arxiv_2303_09363.card_Icc_dvd_and_dvd`,
  `Papers.arxiv_2303_09363.card_Icc_add_dvd_and_dvd_le`,
  `Papers.arxiv_2303_09363.card_divisors_filter_dvd`.
- `main.tex`, Lemma 2.1:
  `Papers.arxiv_2303_09363.abs_sum_Icc_one_div_natFloor_sub_log_le`,
  `Papers.arxiv_2303_09363.sum_Icc_one_div_natFloor_sub_log_isBigO`, and
  `Real.sum_Icc_one_div_le_one_add_log` (from
  `PaperLib.NumberTheory.Harmonic.LogarithmicBound`).
- `main.tex`, Lemma 2.2 (`\label{prod_zeta}`, repaired domain
  $\mathrm{Re}(z) > 1$): `Papers.arxiv_2303_09363.riemannZeta_eulerProduct_of_one_lt_re`,
  `Papers.arxiv_2303_09363.summable_nat_cpow_neg_of_one_lt_re`,
  `Papers.arxiv_2303_09363.not_summable_one_div_natCast_complex`,
  `Papers.arxiv_2303_09363.not_multipliable_riemannZeta_eulerProduct_one`,
  `Papers.arxiv_2303_09363.not_tendsto_prod_primesBelow_eulerProduct_one`.
- `main.tex`, Lemma 2.3:
  `Papers.arxiv_2303_09363.norm_sum_Ioc_stdExp_le_min`,
  `Papers.arxiv_2303_09363.norm_sum_Icc_stdExp_le_inv_two_distInt`.

## Formalization Notes

- Lemma 2.2 (`\label{prod_zeta}`, `arXiv:2303.09363v1`) asserts convergence of the Euler product
  and $\zeta(z)$ for all $z$ with $\mathrm{Re}(z) \ge 1$. At $z = 1$, both the Dirichlet series
  $\sum_{n=1}^\infty n^{-1}$ and the Euler product $\prod_p (1 - p^{-1})^{-1}$ diverge
  (`Papers.arxiv_2303_09363.not_summable_one_div_natCast_complex`,
  `Papers.arxiv_2303_09363.not_multipliable_riemannZeta_eulerProduct_one`,
  `Papers.arxiv_2303_09363.not_tendsto_prod_primesBelow_eulerProduct_one`). Restricting to
  $\mathrm{Re}(z) > 1$ yields the valid statement
  `Papers.arxiv_2303_09363.riemannZeta_eulerProduct_of_one_lt_re`.
-/

public section

namespace Papers.arxiv_2303_09363

open Filter Finset PaperLib
open scoped Asymptotics Topology

/-! ### Arithmetic Mean Value and Asymptotic Equivalence -/

section MeanValue

/-- An arithmetic function `f : ℕ → ℂ` has arithmetic mean value `L : ℂ` if the Cesàro averages
`N⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n` converge to `L` as `N → ∞`. -/
def ArithMeanValue (f : ℕ → ℂ) (L : ℂ) : Prop :=
  Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n) atTop (𝓝 L)

/-- Definitional equality for `Papers.arxiv_2303_09363.ArithMeanValue`. -/
theorem arithMeanValue_def (f : ℕ → ℂ) (L : ℂ) :
    ArithMeanValue f L =
      Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n) atTop (𝓝 L) := by
  unfold ArithMeanValue
  rfl

/-- Characterization of `Papers.arxiv_2303_09363.ArithMeanValue`. -/
@[simp, grind =]
theorem arithMeanValue_iff (f : ℕ → ℂ) (L : ℂ) :
    ArithMeanValue f L ↔
      Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n) atTop (𝓝 L) := by
  unfold ArithMeanValue
  rfl

/-- Equivalence between `ArithMeanValue f L` and the continuous real-variable mean value limit
`x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n → L` as `x → ∞`. -/
theorem arithMeanValue_iff_tendsto_real (f : ℕ → ℂ) (L : ℂ) :
    ArithMeanValue f L ↔
      Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) atTop (𝓝 L) := by
  constructor
  · intro hf
    have hfloor_top : Tendsto (fun x : ℝ ↦ ⌊x⌋₊) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨(b : ℝ), fun x hx ↦ Nat.le_floor hx⟩
    have hS : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) atTop (𝓝 L) :=
      ((arithMeanValue_iff f L).mp hf).comp hfloor_top
    have hlow : Tendsto (fun x : ℝ ↦ 1 - 1 / x) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at hlow
    have hratio_real : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hx_pos : 0 < x := zero_lt_one.trans_le hx
        have hlt : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
        rw [show 1 - 1 / x = (x - 1) / x by field_simp [hx_pos.ne']]
        exact div_le_div_of_nonneg_right hlt.le hx_pos.le
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hx_pos : 0 < x := zero_lt_one.trans_le hx
        exact (div_le_one hx_pos).mpr (Nat.floor_le hx_pos.le)
    have hratio : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℂ) / (x : ℂ)) atTop (𝓝 1) := by
      have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hratio_real
      simpa [Function.comp_def] using hC
    have hmul :
        Tendsto
          (fun x : ℝ ↦ ((⌊x⌋₊ : ℂ) / (x : ℂ)) * ((⌊x⌋₊ : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n))
          atTop (𝓝 (1 * L)) :=
      hratio.mul hS
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hfl_ne : (⌊x⌋₊ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hx).ne'
    field_simp [hfl_ne, hx_ne]
  · intro h
    rw [arithMeanValue_iff]
    have hcomp := h.comp tendsto_natCast_atTop_atTop
    refine hcomp.congr fun N ↦ ?_
    simp

/-- Equivalence between `ArithMeanValue f L` and the little-$o$ error estimate
`∑_{n=1}^N f(n) - N L = o(N)`. -/
theorem arithMeanValue_iff_isLittleO (f : ℕ → ℂ) (L : ℂ) :
    ArithMeanValue f L ↔
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, f n) - (N : ℂ) * L) =o[atTop]
        (fun N : ℕ ↦ (N : ℝ)) := by
  have hnorm :
      ((fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, f n) - (N : ℂ) * L) =o[atTop]
          (fun N : ℕ ↦ (N : ℝ))) ↔
        ((fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, f n) - (N : ℂ) * L) =o[atTop]
          (fun N : ℕ ↦ (N : ℂ))) := by
    simp only [Asymptotics.isLittleO_iff, Complex.norm_natCast, Real.norm_natCast]
  rw [hnorm, Asymptotics.isLittleO_iff_tendsto' ?_]
  · rw [arithMeanValue_iff, ← tendsto_sub_nhds_zero_iff]
    refine tendsto_congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
  · filter_upwards [eventually_ge_atTop 1] with N hN hN0
    exact absurd (Nat.cast_eq_zero.mp hN0) (by omega)

/-- If `f` has nonzero arithmetic mean value `L`, then `∑_{n=1}^N f(n) ~ N L` as `N → ∞`. -/
theorem isEquivalent_of_arithMeanValue {f : ℕ → ℂ} {L : ℂ} (hf : ArithMeanValue f L)
    (hL : L ≠ 0) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n) ~[atTop] (fun N : ℕ ↦ (N : ℂ) * L) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hdiv : Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n) / L) atTop
      (𝓝 (L / L)) :=
    (arithMeanValue_iff f L |>.mp hf).div_const L
  rw [div_self hL] at hdiv
  refine hdiv.congr fun N ↦ ?_
  dsimp
  rw [inv_mul_eq_div, div_div]

end MeanValue

/-! ### Harmonic Sum Asymptotic Expansion -/

section HarmonicAsymptotics

/-- Explicit quantitative bound on the harmonic sum asymptotic remainder:
for every `x ≥ 1`, `|∑_{n=1}^{⌊x⌋₊} 1/n - log x - γ| ≤ 2 / x`. -/
theorem abs_sum_Icc_one_div_natFloor_sub_log_le {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / n) - Real.log x - Real.eulerMascheroniConstant| ≤
      2 / x := by
  set N : ℕ := ⌊x⌋₊
  have hN : 1 ≤ N := Nat.floor_pos.mpr hx
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hharm : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) = (harmonic N : ℝ) :=
    Real.sum_Icc_one_div_eq_harmonic N
  have hE_nonneg : 0 ≤ (harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant := by
    simpa [Real.genEulerSeq_one_left hN, Real.genEulerConstant_one] using
      Real.sub_genEulerConstant_nonneg zero_lt_one hN
  have hE_le : (harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant ≤ 1 / (N : ℝ) := by
    have hle := Real.genEulerSeq_sub_genEulerConstant_le zero_lt_one hN
    rw [Real.genEulerSeq_one_left hN, Real.genEulerConstant_one, Real.rpow_neg_one] at hle
    simpa [one_div] using hle
  have hlog_nonneg : 0 ≤ Real.log x - Real.log N :=
    sub_nonneg.mpr (Real.log_le_log hN_pos hNx)
  have hlog_le : Real.log x - Real.log N ≤ 1 / (N : ℝ) := by
    rw [← Real.log_div hx_pos.ne' hN_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx_pos hN_pos)
    have h2 : x / (N : ℝ) - 1 ≤ 1 / (N : ℝ) := by
      rw [div_sub_one hN_pos.ne']
      exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
    exact h1.trans h2
  have hdiff_abs :
      |(harmonic N : ℝ) - Real.log x - Real.eulerMascheroniConstant| ≤ 1 / (N : ℝ) := by
    have hsplit : (harmonic N : ℝ) - Real.log x - Real.eulerMascheroniConstant =
        ((harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant) -
          (Real.log x - Real.log N) := by ring
    rw [hsplit, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hx_le_twoN : x ≤ 2 * (N : ℝ) := by
    have h1N : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    linarith
  have hinv_le : 1 / (N : ℝ) ≤ 2 / x := by
    rw [div_le_div_iff₀ hN_pos hx_pos]
    linarith
  rw [hharm]
  exact hdiff_abs.trans hinv_le

/-- Harmonic sum asymptotic expansion `∑_{n=1}^{⌊x⌋₊} 1/n - log x - γ = O(1 / x)` as
`x → ∞`. -/
theorem sum_Icc_one_div_natFloor_sub_log_isBigO :
    (fun x : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / n) - Real.log x - Real.eulerMascheroniConstant) =O[
        atTop]
      (fun x : ℝ ↦ 1 / x) := by
  refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hx_pos)]
  calc
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / n) - Real.log x - Real.eulerMascheroniConstant|
      ≤ 2 / x := abs_sum_Icc_one_div_natFloor_sub_log_le hx
    _ = 2 * (1 / x) := by ring

end HarmonicAsymptotics

/-! ### Riemann Zeta Euler Product and $z = 1$ Divergence -/

section ZetaEulerProduct

/-- For `1 < z.re`, the Riemann zeta Euler product converges unconditionally to `riemannZeta z`. -/
theorem riemannZeta_eulerProduct_of_one_lt_re {z : ℂ} (hz : 1 < z.re) :
    HasProd (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-z))⁻¹) (riemannZeta z) ∧
      ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-z))⁻¹ = riemannZeta z :=
  ⟨riemannZeta_eulerProduct_hasProd hz, riemannZeta_eulerProduct_tprod hz⟩

/-- For `1 < z.re`, the Dirichlet series `n ↦ (n : ℂ) ^ (-z)` (sending `0` to `0`) is
norm-summable. -/
theorem summable_norm_nat_cpow_neg_of_one_lt_re {z : ℂ} (hz : 1 < z.re) :
    Summable (fun n : ℕ ↦ ‖(n : ℂ) ^ (-z)‖) := by
  simpa [riemannZetaSummandHom] using summable_riemannZetaSummand hz

/-- For `1 < z.re`, the Dirichlet series `n ↦ (n : ℂ) ^ (-z)` (sending `0` to `0`) is summable. -/
theorem summable_nat_cpow_neg_of_one_lt_re {z : ℂ} (hz : 1 < z.re) :
    Summable (fun n : ℕ ↦ (n : ℂ) ^ (-z)) :=
  (summable_norm_nat_cpow_neg_of_one_lt_re hz).of_norm

/-- For `1 < z.re`, `∑' n : ℕ, (n : ℂ) ^ (-z) = riemannZeta z`. -/
theorem tsum_nat_cpow_neg_of_one_lt_re {z : ℂ} (hz : 1 < z.re) :
    ∑' n : ℕ, (n : ℂ) ^ (-z) = riemannZeta z := by
  simpa [riemannZetaSummandHom] using tsum_riemannZetaSummand hz

/-- The complex harmonic series `∑ n, (n : ℂ)⁻¹` diverges. -/
theorem not_summable_one_div_natCast_complex :
    ¬ Summable (fun n : ℕ ↦ ((n : ℂ))⁻¹) := by
  intro h
  have hreal : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    refine Complex.summable_ofReal.mp ?_
    refine h.congr fun n ↦ ?_
    simp
  exact Real.not_summable_natCast_inv hreal

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hs0
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hih := ih hs0
    nlinarith [mul_le_mul_of_nonneg_left hih (by linarith : 0 ≤ 1 + f a)]

private lemma one_add_inv_le_one_sub_inv {p : Nat.Primes} :
    1 + 1 / (p : ℝ) ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  have h1p_pos : 0 < 1 - (p : ℝ)⁻¹ := by
    rw [sub_pos, inv_lt_one_iff₀]
    exact Or.inr (by linarith)
  rw [inv_eq_one_div, le_div_iff₀ h1p_pos]
  calc
    (1 + 1 / (p : ℝ)) * (1 - (p : ℝ)⁻¹)
      = 1 - ((p : ℝ)⁻¹) ^ 2 := by rw [one_div]; ring
    _ ≤ 1 := by nlinarith [sq_nonneg ((p : ℝ)⁻¹)]

private lemma norm_eulerFactor_one (p : Nat.Primes) :
    ‖(1 - (p : ℂ) ^ (-(1 : ℂ)))⁻¹‖ = (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  have h1p_nonneg : 0 ≤ 1 - (p : ℝ)⁻¹ := by
    rw [sub_nonneg, inv_le_one_iff₀]
    exact Or.inr (by linarith)
  have hcast : (1 - (p : ℂ) ^ (-(1 : ℂ)))⁻¹ = (((1 - (p : ℝ)⁻¹)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.cpow_neg_one]
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h1p_nonneg)]

private lemma one_add_sum_inv_primes_le_prod (s : Finset Nat.Primes) :
    1 + ∑ p ∈ s, (1 / (p : ℝ)) ≤ ∏ p ∈ s, (1 - (p : ℝ)⁻¹)⁻¹ := by
  calc
    1 + ∑ p ∈ s, (1 / (p : ℝ))
      ≤ ∏ p ∈ s, (1 + 1 / (p : ℝ)) :=
        one_add_sum_le_prod_one_add s fun p _ ↦ by positivity
    _ ≤ ∏ p ∈ s, (1 - (p : ℝ)⁻¹)⁻¹ :=
        Finset.prod_le_prod₀ (fun p _ ↦ by positivity) fun p _ ↦ one_add_inv_le_one_sub_inv

private lemma one_le_one_sub_inv_prime (p : Nat.Primes) : (1 : ℝ) ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
  have h : 0 ≤ 1 / (p : ℝ) := by positivity
  linarith [one_add_inv_le_one_sub_inv (p := p)]

/-- The Riemann zeta Euler product diverges at `z = 1` (not unconditionally multipliable). -/
theorem not_multipliable_riemannZeta_eulerProduct_one :
    ¬ Multipliable (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-(1 : ℂ)))⁻¹) := by
  classical
  intro h
  have hnorm : Multipliable (fun p : Nat.Primes ↦ (1 - (p : ℝ)⁻¹)⁻¹) :=
    (Multipliable.norm h).congr norm_eulerFactor_one
  obtain ⟨r₁, _, s₁, hs₁⟩ := Multipliable.eventually_bounded_finsetProd hnorm
  have hbound : ∀ s : Finset Nat.Primes, ∑ p ∈ s, (1 / (p : ℝ)) ≤ r₁ := by
    intro s
    have hprod_le : ∏ p ∈ s, (1 - (p : ℝ)⁻¹)⁻¹ ≤ ∏ p ∈ s ∪ s₁, (1 - (p : ℝ)⁻¹)⁻¹ :=
      Finset.prod_le_prod_of_subset_of_one_le₀ Finset.subset_union_left
        (fun p _ ↦ zero_le_one.trans (one_le_one_sub_inv_prime p))
        fun p _ _ ↦ one_le_one_sub_inv_prime p
    have hr1 : ∏ p ∈ s ∪ s₁, (1 - (p : ℝ)⁻¹)⁻¹ ≤ r₁ := hs₁ (s ∪ s₁) Finset.subset_union_right
    linarith [one_add_sum_inv_primes_le_prod s]
  exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ ↦ by positivity) hbound)

/-- Even the ordered partial Euler products `∏_{p < N} (1 - p⁻¹)⁻¹` diverge at `z = 1`. -/
theorem not_tendsto_prod_primesBelow_eulerProduct_one :
    ¬ ∃ L : ℂ,
      Tendsto (fun N : ℕ ↦ ∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-(1 : ℂ)))⁻¹) atTop (𝓝 L) := by
  classical
  rintro ⟨L, hL⟩
  have hnorm : Tendsto (fun N : ℕ ↦ ∏ p ∈ N.primesBelow, (1 - (p : ℝ)⁻¹)⁻¹) atTop (𝓝 ‖L‖) := by
    refine (hL.norm).congr fun N ↦ ?_
    rw [norm_prod]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primesBelow hp
    exact norm_eulerFactor_one ⟨p, hp_prime⟩
  obtain ⟨B, hB⟩ := hnorm.bddAbove_range
  have hbound : ∀ s : Finset Nat.Primes, ∑ p ∈ s, (1 / (p : ℝ)) ≤ B := by
    intro s
    let val : Nat.Primes → ℕ := fun p ↦ (p : ℕ)
    let N : ℕ := s.sup val + 1
    have hsub : s.image val ⊆ N.primesBelow := by
      intro p hp
      rw [Finset.mem_image] at hp
      rcases hp with ⟨q, hqs, rfl⟩
      exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (Finset.le_sup hqs), q.prop⟩
    have hinj : Set.InjOn val s := fun _ _ _ _ h ↦ Subtype.ext h
    have hprod_le :
        ∏ p ∈ s, (1 - (p : ℝ)⁻¹)⁻¹ ≤ ∏ p ∈ N.primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ := by
      refine Finset.prod_le_prod_of_injOn₀ val hinj hsub (fun _ _ ↦ le_rfl)
        (fun p _ ↦ zero_le_one.trans (one_le_one_sub_inv_prime p)) fun p hp _ ↦ ?_
      exact one_le_one_sub_inv_prime ⟨p, Nat.prime_of_mem_primesBelow hp⟩
    have hleB : ∏ p ∈ N.primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ ≤ B := hB ⟨N, rfl⟩
    linarith [one_add_sum_inv_primes_le_prod s]
  exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ ↦ by positivity) hbound)

end ZetaEulerProduct

/-! ### Korobov Exponential Sum Bound -/

section ExponentialSums

private lemma sum_Ioc_add_nat_stdExp (q : ℤ) (p : ℕ) (α : ℝ) :
    ∑ k ∈ Finset.Ioc q (q + (p : ℤ)), CircleMethod.stdExp ((k : ℝ) * α) =
      CircleMethod.stdExp (((q + 1 : ℤ) : ℝ) * α) *
        ∑ j ∈ Finset.range p, CircleMethod.stdExp α ^ j := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hins : Finset.Ioc q (q + ((p + 1 : ℕ) : ℤ)) =
        insert (q + (p : ℤ) + 1) (Finset.Ioc q (q + (p : ℤ))) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have hnotmem : q + (p : ℤ) + 1 ∉ Finset.Ioc q (q + (p : ℤ)) := by
      simp only [Finset.mem_Ioc]
      omega
    rw [hins, Finset.sum_insert hnotmem, ih, Finset.sum_range_succ, mul_add, add_comm]
    congr 1
    rw [show ((q + (p : ℤ) + 1 : ℤ) : ℝ) * α =
        ((q + 1 : ℤ) : ℝ) * α + (p : ℝ) * α by push_cast; ring,
      CircleMethod.stdExp_add, CircleMethod.stdExp_nat_mul]

/-- Korobov's linear exponential sum bound: for `α : ℝ`, `p : ℕ` (`0 < p`), and `q : ℤ`, if
`Real.distInt α ≠ 0`, then
`‖∑ k ∈ Finset.Ioc q (q + p), CircleMethod.stdExp (k * α)‖ ≤ min p (1 / (2 * Real.distInt α))`.
-/
theorem norm_sum_Ioc_stdExp_le_min {α : ℝ} {p : ℕ} (hp : 0 < p) (q : ℤ)
    (hα : Real.distInt α ≠ 0) :
    ‖∑ k ∈ Finset.Ioc q (q + (p : ℤ)), CircleMethod.stdExp ((k : ℝ) * α)‖ ≤
      min (p : ℝ) (1 / (2 * Real.distInt α)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have htriv :
      ‖∑ k ∈ Finset.Ioc q (q + ((m + 1 : ℕ) : ℤ)), CircleMethod.stdExp ((k : ℝ) * α)‖ ≤
        ((m + 1 : ℕ) : ℝ) := by
    calc
      ‖∑ k ∈ Finset.Ioc q (q + ((m + 1 : ℕ) : ℤ)), CircleMethod.stdExp ((k : ℝ) * α)‖
        ≤ ∑ k ∈ Finset.Ioc q (q + ((m + 1 : ℕ) : ℤ)),
            ‖CircleMethod.stdExp ((k : ℝ) * α)‖ := norm_sum_le _ _
      _ = ((Finset.Ioc q (q + ((m + 1 : ℕ) : ℤ))).card : ℝ) := by simp
      _ = ((m + 1 : ℕ) : ℝ) := by
          rw [Int.card_Ioc, add_sub_cancel_left]
          simp
  have hpos : 0 < Real.distInt α := lt_of_le_of_ne (Real.distInt_nonneg α) hα.symm
  have h4 : 4 * Real.distInt α ≤ ‖CircleMethod.stdExp α - 1‖ :=
    CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one α
  have hne1 : CircleMethod.stdExp α ≠ 1 := fun heq ↦ by
    rw [heq, sub_self, norm_zero] at h4
    linarith
  refine le_min htriv ?_
  rw [sum_Ioc_add_nat_stdExp, geom_sum_eq hne1, norm_mul, CircleMethod.norm_stdExp, one_mul,
    norm_div]
  have hnum : ‖CircleMethod.stdExp α ^ (m + 1) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, CircleMethod.norm_stdExp, one_pow, norm_one]
    norm_num
  have hstep : ‖CircleMethod.stdExp α ^ (m + 1) - 1‖ / ‖CircleMethod.stdExp α - 1‖ ≤
      2 / (4 * Real.distInt α) :=
    div_le_div₀ zero_le_two hnum (by positivity) h4
  have hdiv : 2 / (4 * Real.distInt α) = 1 / (2 * Real.distInt α) := by
    have hne : Real.distInt α ≠ 0 := hpos.ne'
    field_simp [hne]
    norm_num
  exact hstep.trans_eq hdiv

/-- Specialization of `norm_sum_Ioc_stdExp_le_min` to `Finset.Icc 1 N` (valid for all `N : ℕ`,
including `N = 0`). -/
theorem norm_sum_Icc_stdExp_le_inv_two_distInt (N : ℕ) {α : ℝ} (hα : Real.distInt α ≠ 0) :
    ‖∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * α)‖ ≤ 1 / (2 * Real.distInt α) := by
  have hpos : 0 < Real.distInt α := lt_of_le_of_ne (Real.distInt_nonneg α) hα.symm
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Finset.Icc_eq_empty (by decide)]
    simp only [Finset.sum_empty, norm_zero]
    positivity
  · have hbij : ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * α) =
        ∑ k ∈ Finset.Ioc (0 : ℤ) (0 + (N : ℤ)), CircleMethod.stdExp ((k : ℝ) * α) := by
      refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_Icc] at hn
        rw [Finset.mem_Ioc]
        omega
      · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_Ioc] at hk
        refine ⟨k.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
        exact Int.toNat_of_nonneg (by omega)
      · intro n _
        simp
    rw [hbij]
    exact (norm_sum_Ioc_stdExp_le_min hN 0 hα).trans (min_le_right _ _)

end ExponentialSums

/-! ### Real $p$-Series and Real-Argument Riemann Zeta Helpers -/

section RealZetaHelpers

/-- For `1 < r`, the real $p$-series `n ↦ if n = 0 then 0 else (n : ℝ) ^ (-r)` is summable. -/
theorem summable_one_div_rpow_of_one_lt {r : ℝ} (hr : 1 < r) :
    Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-r)) := by
  refine (Real.summable_nat_rpow_inv.mpr hr).congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith : r ≠ 0)]
  · simp [hn, Real.rpow_neg (Nat.cast_nonneg n)]

/-- For real `x > 1`, `riemannZeta (x : ℂ)` is the complex coercion of the real $p$-series
`∑' n : ℕ, if n = 0 then 0 else (n : ℝ) ^ (-x)`. -/
theorem riemannZeta_ofReal_eq_ofReal_tsum {x : ℝ} (hx : 1 < x) :
    riemannZeta (x : ℂ) =
      ((∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-x) : ℝ) : ℂ) := by
  have hx_re : 1 < (x : ℂ).re := by simpa using hx
  rw [zeta_eq_tsum_one_div_nat_cpow hx_re]
  have hterm : (fun n : ℕ ↦ 1 / (n : ℂ) ^ (x : ℂ)) =
      fun n : ℕ ↦ ((if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-x) : ℝ) : ℂ) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (by linarith : x ≠ 0)
      simp [Complex.zero_cpow hx0]
    · have hx0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hx0]
      simp [hn, Real.rpow_neg hx0]
  rw [hterm, Complex.ofReal_tsum]

/-- For real `x > 1`, `(riemannZeta (x : ℂ)).re` equals `∑' n : ℕ, if n = 0 then 0 else n ^ (-x)`.
-/
theorem riemannZeta_ofReal_eq_tsum {x : ℝ} (hx : 1 < x) :
    (riemannZeta (x : ℂ)).re = ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-x) := by
  rw [riemannZeta_ofReal_eq_ofReal_tsum hx, Complex.ofReal_re]

/-- For real `x > 1`, `(riemannZeta (x : ℂ)).im = 0`. -/
theorem riemannZeta_ofReal_im_eq_zero {x : ℝ} (hx : 1 < x) :
    (riemannZeta (x : ℂ)).im = 0 := by
  rw [riemannZeta_ofReal_eq_ofReal_tsum hx, Complex.ofReal_im]

/-- For real `x > 1`, `1 < (riemannZeta (x : ℂ)).re`. -/
theorem one_lt_riemannZeta_re_of_one_lt {x : ℝ} (hx : 1 < x) :
    1 < (riemannZeta (x : ℂ)).re := by
  rw [riemannZeta_ofReal_eq_tsum hx]
  let f : ℕ → ℝ := fun n ↦ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-x)
  have hsum : Summable f := summable_one_div_rpow_of_one_lt hx
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by
    dsimp [f]
    split_ifs <;> positivity
  have hpart : (∑ n ∈ ({1, 2} : Finset ℕ), f n) ≤ ∑' n : ℕ, f n :=
    hsum.sum_le_tsum ({1, 2} : Finset ℕ) fun n _ ↦ hf_nonneg n
  have hsum_val : ∑ n ∈ ({1, 2} : Finset ℕ), f n = 1 + (2 : ℝ) ^ (-x) := by
    rw [Finset.sum_pair (by decide)]
    simp [f]
  have h2pos : 0 < (2 : ℝ) ^ (-x) := by positivity
  linarith

/-- For real `x > 1`, `0 < (riemannZeta (x : ℂ)).re`. -/
theorem riemannZeta_ofReal_re_pos {x : ℝ} (hx : 1 < x) :
    0 < (riemannZeta (x : ℂ)).re :=
  zero_lt_one.trans (one_lt_riemannZeta_re_of_one_lt hx)

/-- For real `x > 1`, the real Euler product `∏_p (1 - p ^ (-x))⁻¹` converges unconditionally
to `(riemannZeta (x : ℂ)).re`. -/
theorem hasProd_riemannZeta_eulerProduct {x : ℝ} (hx : 1 < x) :
    HasProd (fun p : Nat.Primes ↦ (1 - (p : ℝ) ^ (-x))⁻¹) (riemannZeta (x : ℂ)).re := by
  have hx_re : 1 < (x : ℂ).re := by simpa using hx
  have hC := riemannZeta_eulerProduct_hasProd hx_re
  have hre : Filter.Tendsto (fun s : Finset Nat.Primes ↦
      ((∏ p ∈ s, (1 - (p : ℂ) ^ (-(x : ℂ)))⁻¹).re))
      Filter.atTop (nhds (riemannZeta (x : ℂ)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hC
  refine hre.congr fun s ↦ ?_
  have hprod : ∏ p ∈ s, (1 - (p : ℂ) ^ (-(x : ℂ)))⁻¹ =
      ((∏ p ∈ s, (1 - (p : ℝ) ^ (-x))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hp0 : (0 : ℝ) ≤ (p : ℕ) := Nat.cast_nonneg _
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hp0]
    push_cast
    rfl
  rw [hprod, Complex.ofReal_re]

/-- For real `x > 1`, `∏' p : Nat.Primes, (1 - (p : ℝ) ^ (-x))⁻¹ = (riemannZeta (x : ℂ)).re`.
-/
theorem tprod_riemannZeta_eulerProduct {x : ℝ} (hx : 1 < x) :
    ∏' p : Nat.Primes, (1 - (p : ℝ) ^ (-x))⁻¹ = (riemannZeta (x : ℂ)).re :=
  (hasProd_riemannZeta_eulerProduct hx).tprod_eq

end RealZetaHelpers

/-! ### Elementary Arithmetic Recalls -/

section ElementaryRecalls

/-- Product identity relating the generalized gcd and lcm on `s`-th powers. -/
theorem genGcd_pow_mul_lcm {s : ℕ} (hs : 1 ≤ s) (m n : ℕ) :
    Nat.genGcd s (m ^ s) (n ^ s) * Nat.lcm (m ^ s) (n ^ s) = m ^ s * n ^ s :=
  Nat.genGcd_pow_mul_lcm hs m n

/-- On `s`-th powers, Klee's totient function agrees with Jordan's totient function. -/
theorem kleeTotient_pow_eq_jordanTotient {s : ℕ} (hs : 1 ≤ s) (r : ℕ) :
    ArithmeticFunction.kleeTotient s (r ^ s) = ArithmeticFunction.jordanTotient s r :=
  ArithmeticFunction.kleeTotient_pow_eq_jordanTotient hs r

/-- Divisor sum identity for Klee's totient evaluated at `s`-th powers. -/
theorem sum_divisors_kleeTotient_pow {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, ArithmeticFunction.kleeTotient s (d ^ s) = n ^ s :=
  ArithmeticFunction.sum_divisors_kleeTotient_pow hs hn

/-- Count of integers in `[1, N]` simultaneously divisible by `d` and `e`. -/
theorem card_Icc_dvd_and_dvd {d e N : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n ∧ e ∣ n)).card = N / Nat.lcm d e :=
  Nat.card_Icc_dvd_and_dvd hd he

/-- Upper bound for the count of integers in `[1, N]` whose shift `n + h` is divisible by
both `d` and `e`. -/
theorem card_Icc_add_dvd_and_dvd_le {d e N h : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n + h ∧ e ∣ n + h)).card ≤ (N + h) / Nat.lcm d e :=
  Nat.card_Icc_add_dvd_and_dvd_le hd he

/-- Count of divisors of `n` that are multiples of a fixed divisor `δ`. -/
theorem card_divisors_filter_dvd {n δ : ℕ} (hn : n ≠ 0) (hδ : δ ∣ n) :
    (n.divisors.filter (δ ∣ ·)).card = ArithmeticFunction.sigma 0 (n / δ) :=
  Nat.card_divisors_filter_dvd hn hδ

end ElementaryRecalls

end Papers.arxiv_2303_09363
