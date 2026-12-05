module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Muhammet Boran, John Byun, Zhangze Li, Steven J. Miller, Stephanie Reyes, "Sums of Powers of
Primes in Arithmetic Progression", arXiv:2309.16007 (v1), https://arxiv.org/abs/2309.16007v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2309_16007.StieltjesAP

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Main Theorem 1: Asymptotic Approximation of Prime Power Sums in Arithmetic Progressions

This module formalizes Theorem 1.1 and its proof (Section 2.1, Eq. (2.4) and line 397) of
Boran--Byun--Li--Miller--Reyes (`arXiv:2309.16007v1`).

## Main declarations

- `Papers.arxiv_2309_16007.hasDerivAt_logIntegral`: derivative of `TauCeti.Real.logIntegral` at
  `x > 1`.
- `Papers.arxiv_2309_16007.rpow_mul_logIntegral_sub_integral_eq`: integration by parts identity
  `x^k Li(x) - k ∫_2^x t^(k-1) Li(t) dt = ∫_2^x t^k / log t dt`.
- `Papers.arxiv_2309_16007.integral_rpow_div_log_eq_logIntegral_sub`: substitution `u = t^(k+1)`
  giving `∫_2^x t^k / log t dt = Li(x^(k+1)) - Li(2^(k+1))` for `k > -1`.
- `Papers.arxiv_2309_16007.primePowerSumAP_sub_primeCountingAP_rpow_eq`: exact decomposition
  identity (Eq. (2.4)) relating `π_k(x; m, n) - π(x^(k+1); m, n)` to the Siegel–Walfisz error `E`.
- `Papers.arxiv_2309_16007.primePowerSumAP_sub_primeCountingAP_isBigO_pos`,
  `Papers.arxiv_2309_16007.primePowerSumAP_sub_primeCountingAP_isBigO_neg`,
  `Papers.arxiv_2309_16007.primePowerSumAP_zero_sub_primeCountingAP_rpow`,
  `Papers.arxiv_2309_16007.primePowerSumAP_sub_primeCountingAP_isBigO`: Theorem 1.1 giving
  `π_k(x; m, n) - π(x^(k+1); m, n) = O(x^(k+1) exp(-(1/2) α √(log x)))` for `k > 0`,
  `O(x^(k+1) exp(-(1/2) α √((k+1) log x)))` for `-1 < k < 0`, and `0` for `k = 0`.
- `Papers.arxiv_2309_16007.primePowerSumAP_isEquivalent_primeCountingAP`: asymptotic equivalence
  `π_k(x; m, n) ~ π(x^(k+1); m, n)` as `x → ∞` for all `k > -1` (`main.tex`, line 397).

## Source correspondence

`main.tex` (`arXiv:2309.16007v1`):
- Theorem 1.1 (lines 243–255) and Section 2.1 (Eq. (2.4), lines 286–399): all main declarations
  of this module. (The endpoint subtlety at `p = 2` in Eq. (2.3) is handled via
  `primePowerSumAP_eq_rpow_mul_sub_integral` in `StieltjesAP`.)
-/

public section

namespace Papers.arxiv_2309_16007

open Asymptotics Filter MeasureTheory
open scoped Topology

/-! ### Logarithmic integral calculus and change of variables -/

/-- For `1 < x`, `TauCeti.Real.logIntegral` is differentiable with derivative `(Real.log x)⁻¹`. -/
theorem hasDerivAt_logIntegral {x : ℝ} (hx : 1 < x) :
    HasDerivAt TauCeti.Real.logIntegral (Real.log x)⁻¹ x := by
  have hfun : TauCeti.Real.logIntegral = fun t : ℝ ↦ ∫ u in (2 : ℝ)..t, (Real.log u)⁻¹ :=
    funext TauCeti.Real.logIntegral_def
  rw [hfun]
  have hint : IntervalIntegrable (fun u : ℝ ↦ (Real.log u)⁻¹) volume 2 x := by
    simpa using TauCeti.Real.intervalIntegrable_inv_log_pow 1 one_lt_two hx
  have hmeas : StronglyMeasurableAtFilter (fun u : ℝ ↦ (Real.log u)⁻¹) (𝓝 x) volume := by
    simpa using (TauCeti.Real.continuousOn_inv_log_pow 1).stronglyMeasurableAtFilter
      isOpen_Ioi x hx
  have hcont : ContinuousAt (fun u : ℝ ↦ (Real.log u)⁻¹) x := by
    simpa using (TauCeti.Real.continuousOn_inv_log_pow 1).continuousAt (Ioi_mem_nhds hx)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont

/-- Integration by parts for `TauCeti.Real.logIntegral`: for any `k : ℝ` and `x ≥ 2`,
`x ^ k * Li x - k * ∫ t in 2..x, t ^ (k - 1) * Li t = ∫ t in 2..x, t ^ k / log t`. -/
theorem rpow_mul_logIntegral_sub_integral_eq (k : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    x ^ k * TauCeti.Real.logIntegral x -
        k * (∫ t in (2 : ℝ)..x, t ^ (k - 1) * TauCeti.Real.logIntegral t) =
      ∫ t in (2 : ℝ)..x, t ^ k / Real.log t := by
  have hu : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun s : ℝ ↦ s ^ k) (k * t ^ (k - 1)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hx] at ht
    exact Real.hasDerivAt_rpow_const (p := k) (Or.inl (by linarith [ht.1]))
  have hv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt TauCeti.Real.logIntegral (Real.log t)⁻¹ t := fun t ht ↦ by
    rw [Set.uIcc_of_le hx] at ht
    exact hasDerivAt_logIntegral (by linarith [ht.1])
  have hu' : IntervalIntegrable (fun t : ℝ ↦ k * t ^ (k - 1)) volume 2 x := by
    refine ContinuousOn.intervalIntegrable_of_Icc hx ?_
    refine continuousOn_const.mul fun t ht ↦ ?_
    exact (Real.continuousAt_rpow_const t (k - 1) (Or.inl (by linarith [ht.1]))).continuousWithinAt
  have hv' : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume 2 x := by
    simpa using TauCeti.Real.intervalIntegrable_inv_log_pow 1 one_lt_two (by linarith)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  simp only [TauCeti.Real.logIntegral_two, mul_zero, sub_zero] at hibp
  have hdiv : (∫ t in (2 : ℝ)..x, t ^ k * (Real.log t)⁻¹) =
      ∫ t in (2 : ℝ)..x, t ^ k / Real.log t := by
    refine intervalIntegral.integral_congr fun t _ ↦ (div_eq_mul_inv _ _).symm
  have hmul : (∫ t in (2 : ℝ)..x, (k * t ^ (k - 1)) * TauCeti.Real.logIntegral t) =
      k * ∫ t in (2 : ℝ)..x, t ^ (k - 1) * TauCeti.Real.logIntegral t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  linarith [hibp, hdiv, hmul]

/-- Substitution `u = t ^ (k + 1)` via the Fundamental Theorem of Calculus: for `k > -1` and
`x ≥ 2`, `∫ t in 2..x, t ^ k / log t = Li(x ^ (k + 1)) - Li(2 ^ (k + 1))`. -/
theorem integral_rpow_div_log_eq_logIntegral_sub {k : ℝ} (hk : -1 < k) {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, t ^ k / Real.log t =
      TauCeti.Real.logIntegral (x ^ (k + 1)) - TauCeti.Real.logIntegral ((2 : ℝ) ^ (k + 1)) := by
  have hk1 : 0 < k + 1 := by linarith
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun s : ℝ ↦ TauCeti.Real.logIntegral (s ^ (k + 1))) (t ^ k / Real.log t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht_pos : 0 < t := by linarith
    have hp_gt1 : 1 < t ^ (k + 1) := Real.one_lt_rpow ht1 hk1
    have hli := hasDerivAt_logIntegral hp_gt1
    have hpow := Real.hasDerivAt_rpow_const (p := k + 1) (Or.inl ht_pos.ne')
    have hcomp : HasDerivAt (fun s : ℝ ↦ TauCeti.Real.logIntegral (s ^ (k + 1)))
        ((Real.log (t ^ (k + 1)))⁻¹ * ((k + 1) * t ^ (k + 1 - 1))) t :=
      hli.comp t hpow
    convert hcomp using 1
    rw [Real.log_rpow ht_pos (k + 1), add_sub_cancel_right]
    have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    field_simp [hk1.ne', hlog_ne]
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ k / Real.log t) volume 2 x := by
    refine ContinuousOn.intervalIntegrable_of_Icc hx ?_
    refine ContinuousOn.div (fun t ht ↦ ?_) (Real.continuousOn_log.mono fun t ht ↦ ?_)
      fun t ht ↦ (Real.log_pos (by linarith [ht.1])).ne'
    · exact (Real.continuousAt_rpow_const t k (Or.inl (by linarith [ht.1]))).continuousWithinAt
    · exact ne_of_gt (by linarith [ht.1])
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-! ### Exact decomposition identity -/

/-- Exact decomposition identity for `primePowerSumAP`: for `k > -1`, `x ≥ 2`, `m > 0`, and
`n : ℕ`, with `E(y) := π(y; m, n) - Li(y) / φ(m)`,
`π_k(x; m, n) - π(x^(k+1); m, n) =
  -E(x^(k+1)) - Li(2^(k+1)) / φ(m) + x^k E(x) - k ∫_2^x t^(k-1) E(t) dt`. -/
theorem primePowerSumAP_sub_primeCountingAP_rpow_eq {k : ℝ} (hk : -1 < k) {x : ℝ} (hx : 2 ≤ x)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    let E : ℝ → ℝ :=
      fun y ↦ (primeCountingAP y m n : ℝ) - TauCeti.Real.logIntegral y / (m.totient : ℝ)
    primePowerSumAP k x m n - (primeCountingAP (x ^ (k + 1)) m n : ℝ) =
      -E (x ^ (k + 1)) - TauCeti.Real.logIntegral ((2 : ℝ) ^ (k + 1)) / (m.totient : ℝ) +
        x ^ k * E x - k * (∫ t in (2 : ℝ)..x, t ^ (k - 1) * E t) := by
  intro E
  have habel := primePowerSumAP_eq_rpow_mul_sub_integral k hx m n
  have hpi_mono : Monotone (fun t : ℝ ↦ (primeCountingAP t m n : ℝ)) :=
    fun _ _ hxy ↦ Nat.cast_le.mpr (primeCountingAP_mono hxy m n)
  have hrpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ (k - 1)) (Set.Icc (2 : ℝ) x) := by
    intro t ht
    exact (Real.continuousAt_rpow_const t (k - 1) (Or.inl (by linarith [ht.1]))).continuousWithinAt
  have hpi_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (k - 1) * (primeCountingAP t m n : ℝ))
      volume 2 x := by
    have h2x : Set.uIcc (2 : ℝ) x ⊆ Set.Icc (2 : ℝ) x := by rw [Set.uIcc_of_le hx]
    simpa [mul_comm] using (hpi_mono.intervalIntegrable (a := 2) (b := x)).mul_continuousOn
      (hrpow_cont.mono h2x)
  have hli_cont : ContinuousOn TauCeti.Real.logIntegral (Set.Icc (2 : ℝ) x) := fun t ht ↦
    (hasDerivAt_logIntegral (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hli_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (k - 1) * TauCeti.Real.logIntegral t)
      volume 2 x :=
    (hrpow_cont.mul hli_cont).intervalIntegrable_of_Icc hx
  have hli_div_int : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (k - 1) * (TauCeti.Real.logIntegral t / (m.totient : ℝ))) volume 2 x := by
    have heq : (fun t : ℝ ↦ t ^ (k - 1) * (TauCeti.Real.logIntegral t / (m.totient : ℝ))) =
        fun t : ℝ ↦ (m.totient : ℝ)⁻¹ * (t ^ (k - 1) * TauCeti.Real.logIntegral t) := by
      ext t; ring
    rw [heq]
    exact hli_int.const_mul _
  have hsplit_int : ∫ t in (2 : ℝ)..x, t ^ (k - 1) * E t =
      (∫ t in (2 : ℝ)..x, t ^ (k - 1) * (primeCountingAP t m n : ℝ)) -
        (∫ t in (2 : ℝ)..x, t ^ (k - 1) * TauCeti.Real.logIntegral t) / (m.totient : ℝ) := by
    have hfun : (fun t : ℝ ↦ t ^ (k - 1) * E t) =
        fun t : ℝ ↦ t ^ (k - 1) * (primeCountingAP t m n : ℝ) -
          t ^ (k - 1) * (TauCeti.Real.logIntegral t / (m.totient : ℝ)) := by
      ext t; dsimp only [E]; ring
    rw [hfun, intervalIntegral.integral_sub hpi_int hli_div_int]
    have hdiv_int :
        (∫ t in (2 : ℝ)..x, t ^ (k - 1) * (TauCeti.Real.logIntegral t / (m.totient : ℝ))) =
          (∫ t in (2 : ℝ)..x, t ^ (k - 1) * TauCeti.Real.logIntegral t) / (m.totient : ℝ) := by
      have hfun2 : (fun t : ℝ ↦ t ^ (k - 1) * (TauCeti.Real.logIntegral t / (m.totient : ℝ))) =
          fun t : ℝ ↦ (t ^ (k - 1) * TauCeti.Real.logIntegral t) / (m.totient : ℝ) := by
        ext t; ring
      rw [hfun2, intervalIntegral.integral_div]
    rw [hdiv_int]
  have hpi_int_eq : (∫ t in (2 : ℝ)..x, t ^ (k - 1) * (primeCountingAP t m n : ℝ)) =
      (∫ t in (2 : ℝ)..x, t ^ (k - 1) * TauCeti.Real.logIntegral t) / (m.totient : ℝ) +
        (∫ t in (2 : ℝ)..x, t ^ (k - 1) * E t) := by
    linarith [hsplit_int]
  have hibp := rpow_mul_logIntegral_sub_integral_eq k hx
  have hcov := integral_rpow_div_log_eq_logIntegral_sub hk hx
  have htot_ne : (m.totient : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)).ne'
  have hli_x : TauCeti.Real.logIntegral (x ^ (k + 1)) / (m.totient : ℝ) =
      (primeCountingAP (x ^ (k + 1)) m n : ℝ) - E (x ^ (k + 1)) := by
    dsimp only [E]; ring
  have hpi_x : (primeCountingAP x m n : ℝ) =
      TauCeti.Real.logIntegral x / (m.totient : ℝ) + E x := by
    dsimp only [E]; ring
  calc
    primePowerSumAP k x m n - (primeCountingAP (x ^ (k + 1)) m n : ℝ)
      = x ^ k * (TauCeti.Real.logIntegral x / (m.totient : ℝ) + E x) -
          k * (∫ t in (2 : ℝ)..x, t ^ (k - 1) * (primeCountingAP t m n : ℝ)) -
          (primeCountingAP (x ^ (k + 1)) m n : ℝ) := by
        rw [habel, hpi_x]
    _ = (x ^ k * TauCeti.Real.logIntegral x -
            k * (∫ t in (2 : ℝ)..x, t ^ (k - 1) * TauCeti.Real.logIntegral t)) / (m.totient : ℝ) +
          x ^ k * E x - k * (∫ t in (2 : ℝ)..x, t ^ (k - 1) * E t) -
          (primeCountingAP (x ^ (k + 1)) m n : ℝ) := by
        rw [hpi_int_eq]; ring
    _ = (TauCeti.Real.logIntegral (x ^ (k + 1)) - TauCeti.Real.logIntegral ((2 : ℝ) ^ (k + 1))) /
            (m.totient : ℝ) +
          x ^ k * E x - k * (∫ t in (2 : ℝ)..x, t ^ (k - 1) * E t) -
          (primeCountingAP (x ^ (k + 1)) m n : ℝ) := by
        rw [hibp, hcov]
    _ = -E (x ^ (k + 1)) - TauCeti.Real.logIntegral ((2 : ℝ) ^ (k + 1)) / (m.totient : ℝ) +
          x ^ k * E x - k * (∫ t in (2 : ℝ)..x, t ^ (k - 1) * E t) := by
        rw [sub_div, hli_x]; ring

/-! ### Exponential-saving error bounds and asymptotic equivalence -/

private lemma integral_rpow_mul_exp_neg_half_mul_sqrt_log_isBigO {k α : ℝ} (hk : -1 < k)
    (hα : 0 < α) :
    (fun x : ℝ ↦ ∫ t in (2 : ℝ)..x, t ^ k * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log t)))
      =O[Filter.atTop]
        (fun x : ℝ ↦ x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x))) := by
  have hf_diff : ∀ t ≥ (2 : ℝ),
      DifferentiableAt ℝ (fun u : ℝ ↦ (1 / 2) * α * Real.sqrt (Real.log u)) t :=
    fun t ht ↦ (hasDerivAt_half_mul_sqrt_log α (by linarith)).differentiableAt
  have h1 : Filter.Tendsto
      (fun t : ℝ ↦ t ^ (k + 1) * Real.exp (-(1 / 2 * α * Real.sqrt (Real.log t))))
      Filter.atTop Filter.atTop := by
    simpa [neg_mul] using tendsto_rpow_mul_exp_neg_half_mul_sqrt_log hk hα
  have h2 := tendsto_mul_deriv_half_mul_sqrt_log α
  simpa [neg_mul] using integral_rpow_mul_exp_neg_isBigO hk hf_diff h1 h2

private lemma const_isBigO_rpow_mul_exp_neg_half_mul_sqrt_log {k α : ℝ} (hk : -1 < k)
    (hα : 0 < α) (c : ℝ) :
    (fun _ : ℝ ↦ c) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x))) := by
  have hlim := tendsto_rpow_mul_exp_neg_half_mul_sqrt_log hk hα
  refine Asymptotics.IsBigO.of_bound |c| ?_
  filter_upwards [hlim.eventually_ge_atTop 1] with x hx
  have hnn : 0 ≤ x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x)) := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
  calc
    |c| = |c| * 1 := (mul_one _).symm
    _ ≤ |c| * (x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x))) :=
        mul_le_mul_of_nonneg_left hx (abs_nonneg c)

private lemma primePowerSumAP_sub_primeCountingAP_rpow_isBigO_aux {k : ℝ} (hk : -1 < k)
    {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    ∃ α > 0,
      (fun x : ℝ ↦
          primePowerSumAP k x m n - (primeCountingAP (x ^ (k + 1)) m n : ℝ) +
            ((primeCountingAP (x ^ (k + 1)) m n : ℝ) -
              TauCeti.Real.logIntegral (x ^ (k + 1)) / (m.totient : ℝ)))
        =O[Filter.atTop]
          (fun x : ℝ ↦ x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x))) := by
  obtain ⟨α, hα_pos, C, hC_pos, hbd⟩ := exists_primeCountingAP_sub_logIntegral_bound hm hcop
  let E : ℝ → ℝ := fun y ↦
    (primeCountingAP y m n : ℝ) - TauCeti.Real.logIntegral y / (m.totient : ℝ)
  have hconst : (fun _ : ℝ ↦ -TauCeti.Real.logIntegral ((2 : ℝ) ^ (k + 1)) / (m.totient : ℝ))
      =O[Filter.atTop]
        (fun x : ℝ ↦ x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x))) :=
    const_isBigO_rpow_mul_exp_neg_half_mul_sqrt_log hk hα_pos _
  have hxk : (fun x : ℝ ↦ x ^ k * E x) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x))) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hx_pos k),
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx_pos (k + 1)) (Real.exp_pos _))]
    calc
      x ^ k * |E x|
        ≤ x ^ k * (C * x * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x))) :=
          mul_le_mul_of_nonneg_left (hbd x hx) (Real.rpow_nonneg hx_pos.le k)
      _ = C * (x ^ k * x * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x))) := by ring
      _ = C * (x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x))) := by
          rw [← Real.rpow_add_one hx_pos.ne' k]
  have hint_E : (fun x : ℝ ↦ k * ∫ t in (2 : ℝ)..x, t ^ (k - 1) * E t) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x))) := by
    have hI :=
      (integral_rpow_mul_exp_neg_half_mul_sqrt_log_isBigO hk hα_pos).const_mul_left (|k| * C)
    obtain ⟨M, hM⟩ := hI.bound
    refine Asymptotics.IsBigO.of_bound M ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ), hM] with x hx hMx
    have hE_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (k - 1) * E t) volume 2 x := by
      have hpi_mono : Monotone (fun t : ℝ ↦ (primeCountingAP t m n : ℝ)) :=
        fun _ _ hxy ↦ Nat.cast_le.mpr (primeCountingAP_mono hxy m n)
      have hrpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ (k - 1)) (Set.Icc (2 : ℝ) x) := fun t ht ↦
        (Real.continuousAt_rpow_const t (k - 1) (Or.inl (by linarith [ht.1]))).continuousWithinAt
      have hli_cont : ContinuousOn TauCeti.Real.logIntegral (Set.Icc (2 : ℝ) x) := fun t ht ↦
        (hasDerivAt_logIntegral (by linarith [ht.1])).continuousAt.continuousWithinAt
      have hpi_int : IntervalIntegrable
          (fun t : ℝ ↦ t ^ (k - 1) * (primeCountingAP t m n : ℝ)) volume 2 x := by
        have h2x : Set.uIcc (2 : ℝ) x ⊆ Set.Icc (2 : ℝ) x := by rw [Set.uIcc_of_le hx]
        simpa [mul_comm] using (hpi_mono.intervalIntegrable (a := 2) (b := x)).mul_continuousOn
          (hrpow_cont.mono h2x)
      have hli_int : IntervalIntegrable
          (fun t : ℝ ↦ t ^ (k - 1) * (TauCeti.Real.logIntegral t / (m.totient : ℝ)))
          volume 2 x :=
        (hrpow_cont.mul (hli_cont.div_const _)).intervalIntegrable_of_Icc hx
      simpa [E, mul_sub] using hpi_int.sub hli_int
    have hdom_int : IntervalIntegrable
        (fun t : ℝ ↦ C * (t ^ k * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log t))))
        volume 2 x := by
      refine ContinuousOn.intervalIntegrable_of_Icc hx ?_
      refine continuousOn_const.mul ((ContinuousOn.rpow_const (fun t _ ↦ continuousWithinAt_id)
        fun t ht ↦ Or.inl (by change t ≠ 0; linarith [ht.1])).mul ?_)
      refine Real.continuous_exp.continuousOn.comp (continuousOn_const.mul ?_)
        (fun _ _ ↦ Set.mem_univ _)
      exact (Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (by linarith [ht.1])).sqrt
    have hmono_bd : ∫ t in (2 : ℝ)..x, |t ^ (k - 1) * E t| ≤
        ∫ t in (2 : ℝ)..x, C * (t ^ k * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log t))) := by
      refine intervalIntegral.integral_mono_on hx hE_int.abs hdom_int fun t ht ↦ ?_
      have ht_pos : 0 < t := by linarith [ht.1]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos (k - 1))]
      calc
        t ^ (k - 1) * |E t|
          ≤ t ^ (k - 1) * (C * t * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log t))) :=
            mul_le_mul_of_nonneg_left (hbd t ht.1) (Real.rpow_nonneg ht_pos.le _)
        _ = C * ((t ^ (k - 1) * t) * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log t))) := by ring
        _ = C * (t ^ k * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log t))) := by
            rw [← Real.rpow_add_one ht_pos.ne' (k - 1), sub_add_cancel]
    have h_abs_int : |k * ∫ t in (2 : ℝ)..x, t ^ (k - 1) * E t| ≤
        (|k| * C) *
          ‖∫ t in (2 : ℝ)..x, t ^ k * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log t))‖ := by
      rw [abs_mul]
      calc
        |k| * |∫ t in (2 : ℝ)..x, t ^ (k - 1) * E t|
          ≤ |k| * ∫ t in (2 : ℝ)..x, |t ^ (k - 1) * E t| :=
            mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hx)
              (abs_nonneg k)
        _ ≤ |k| * ∫ t in (2 : ℝ)..x,
              C * (t ^ k * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log t))) :=
            mul_le_mul_of_nonneg_left hmono_bd (abs_nonneg k)
        _ = (|k| * C) *
              ∫ t in (2 : ℝ)..x, t ^ k * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log t)) := by
            rw [intervalIntegral.integral_const_mul]; ring
        _ ≤ (|k| * C) *
              ‖∫ t in (2 : ℝ)..x, t ^ k * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log t))‖ := by
            gcongr; exact Real.le_norm_self _
    have hrhs_nn : 0 ≤ (|k| * C) *
        ‖∫ t in (2 : ℝ)..x, t ^ k * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log t))‖ := by
      positivity
    rw [Real.norm_eq_abs]
    calc
      |k * ∫ t in (2 : ℝ)..x, t ^ (k - 1) * E t|
        ≤ ‖(|k| * C) *
            ∫ t in (2 : ℝ)..x, t ^ k * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log t))‖ := by
          simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC_pos.le] using h_abs_int
      _ ≤ M * ‖x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x))‖ := hMx
  refine ⟨α, hα_pos, ?_⟩
  have hsum := ((hconst.add hxk).sub hint_E)
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hdec := primePowerSumAP_sub_primeCountingAP_rpow_eq hk hx hm n
  dsimp only [E] at hdec ⊢
  rw [neg_div]
  linarith

/-- Positive-exponent prime power sum approximation in arithmetic progressions: for `0 < k` and
coprime `m, n : ℕ` with `0 < m`, there exists `α > 0` such that
`π_k(x; m, n) - π(x^(k+1); m, n) = O(x^(k+1) exp(-(1/2) α √(log x)))` as `x → ∞`. -/
theorem primePowerSumAP_sub_primeCountingAP_isBigO_pos {k : ℝ} (hk : 0 < k) {m n : ℕ}
    (hm : 0 < m) (hcop : Nat.Coprime m n) :
    ∃ α > 0,
      (fun x : ℝ ↦ primePowerSumAP k x m n - (primeCountingAP (x ^ (k + 1)) m n : ℝ))
        =O[Filter.atTop]
          (fun x : ℝ ↦ x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x))) := by
  have hk1 : -1 < k := by linarith
  obtain ⟨α₁, hα₁, hrem⟩ := primePowerSumAP_sub_primeCountingAP_rpow_isBigO_aux hk1 hm hcop
  obtain ⟨α₂, hα₂, C₂, hC₂, hbd₂⟩ := exists_primeCountingAP_sub_logIntegral_bound hm hcop
  let α : ℝ := min α₁ α₂
  have hα : 0 < α := lt_min hα₁ hα₂
  have hrem' : (fun x : ℝ ↦
      primePowerSumAP k x m n - (primeCountingAP (x ^ (k + 1)) m n : ℝ) +
        ((primeCountingAP (x ^ (k + 1)) m n : ℝ) -
          TauCeti.Real.logIntegral (x ^ (k + 1)) / (m.totient : ℝ)))
      =O[Filter.atTop]
        (fun x : ℝ ↦ x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x))) := by
    refine hrem.trans (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog_nn : 0 ≤ Real.sqrt (Real.log x) := Real.sqrt_nonneg _
    have hexp : Real.exp (-(1 / 2) * α₁ * Real.sqrt (Real.log x)) ≤
        Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x)) := by
      refine Real.exp_le_exp.mpr ?_
      have hle : α ≤ α₁ := min_le_left _ _
      nlinarith
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx_pos (k + 1)) (Real.exp_pos _)),
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx_pos (k + 1)) (Real.exp_pos _))]
    exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hx_pos.le _)
  have hE_rpow : (fun x : ℝ ↦
      (primeCountingAP (x ^ (k + 1)) m n : ℝ) -
        TauCeti.Real.logIntegral (x ^ (k + 1)) / (m.totient : ℝ))
      =O[Filter.atTop]
        (fun x : ℝ ↦ x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x))) := by
    refine Asymptotics.IsBigO.of_bound C₂ ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hrpow_ge2 : 2 ≤ x ^ (k + 1) := by
      calc
        (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ x ^ (1 : ℝ) := by rw [Real.rpow_one, Real.rpow_one]; exact hx
        _ ≤ x ^ (k + 1) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hsqrt_ge : Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log (x ^ (k + 1))) := by
      rw [Real.log_rpow hx_pos (k + 1)]
      exact Real.sqrt_le_sqrt (le_mul_of_one_le_left hlog_nn (by linarith))
    have hexp : Real.exp (-(1 / 2) * α₂ * Real.sqrt (Real.log (x ^ (k + 1)))) ≤
        Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x)) := by
      refine Real.exp_le_exp.mpr ?_
      have hle : α ≤ α₂ := min_le_right _ _
      have hmul := mul_le_mul hle hsqrt_ge (Real.sqrt_nonneg _) hα₂.le
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx_pos (k + 1)) (Real.exp_pos _))]
    calc
      |(primeCountingAP (x ^ (k + 1)) m n : ℝ) -
          TauCeti.Real.logIntegral (x ^ (k + 1)) / (m.totient : ℝ)|
        ≤ C₂ * x ^ (k + 1) * Real.exp (-(1 / 2) * α₂ * Real.sqrt (Real.log (x ^ (k + 1)))) :=
          hbd₂ (x ^ (k + 1)) hrpow_ge2
      _ ≤ C₂ * (x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hx_pos.le _)) hC₂.le
  refine ⟨α, hα, (hrem'.sub hE_rpow).congr_left fun x ↦ by ring⟩

/-- Negative-exponent prime power sum approximation in arithmetic progressions: for `-1 < k < 0`
and coprime `m, n : ℕ` with `0 < m`, there exists `α > 0` such that
`π_k(x; m, n) - π(x^(k+1); m, n) = O(x^(k+1) exp(-(1/2) α √((k+1) log x)))` as `x → ∞`. -/
theorem primePowerSumAP_sub_primeCountingAP_isBigO_neg {k : ℝ} (hk1 : -1 < k) (hk0 : k < 0)
    {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    ∃ α > 0,
      (fun x : ℝ ↦ primePowerSumAP k x m n - (primeCountingAP (x ^ (k + 1)) m n : ℝ))
        =O[Filter.atTop]
          (fun x : ℝ ↦
            x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt ((k + 1) * Real.log x))) := by
  obtain ⟨α₁, hα₁, hrem⟩ := primePowerSumAP_sub_primeCountingAP_rpow_isBigO_aux hk1 hm hcop
  obtain ⟨α₂, hα₂, C₂, hC₂, hbd₂⟩ := exists_primeCountingAP_sub_logIntegral_bound hm hcop
  let α : ℝ := min α₁ α₂
  have hα : 0 < α := lt_min hα₁ hα₂
  have hk1_pos : 0 < k + 1 := by linarith
  have hrem' : (fun x : ℝ ↦
      primePowerSumAP k x m n - (primeCountingAP (x ^ (k + 1)) m n : ℝ) +
        ((primeCountingAP (x ^ (k + 1)) m n : ℝ) -
          TauCeti.Real.logIntegral (x ^ (k + 1)) / (m.totient : ℝ)))
      =O[Filter.atTop]
        (fun x : ℝ ↦
          x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt ((k + 1) * Real.log x))) := by
    refine hrem.trans (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    have hsqrt_le : Real.sqrt ((k + 1) * Real.log x) ≤ Real.sqrt (Real.log x) :=
      Real.sqrt_le_sqrt (mul_le_of_le_one_left hlog_nn (by linarith))
    have hexp : Real.exp (-(1 / 2) * α₁ * Real.sqrt (Real.log x)) ≤
        Real.exp (-(1 / 2) * α * Real.sqrt ((k + 1) * Real.log x)) := by
      refine Real.exp_le_exp.mpr ?_
      have hle : α ≤ α₁ := min_le_left _ _
      have h1 : α * Real.sqrt ((k + 1) * Real.log x) ≤ α₁ * Real.sqrt (Real.log x) :=
        mul_le_mul hle hsqrt_le (Real.sqrt_nonneg _) hα₁.le
      linarith
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx_pos (k + 1)) (Real.exp_pos _)),
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx_pos (k + 1)) (Real.exp_pos _))]
    exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hx_pos.le _)
  have hE_rpow : (fun x : ℝ ↦
      (primeCountingAP (x ^ (k + 1)) m n : ℝ) -
        TauCeti.Real.logIntegral (x ^ (k + 1)) / (m.totient : ℝ))
      =O[Filter.atTop]
        (fun x : ℝ ↦
          x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt ((k + 1) * Real.log x))) := by
    refine Asymptotics.IsBigO.of_bound C₂ ?_
    have hrpow_top : Filter.Tendsto (fun x : ℝ ↦ x ^ (k + 1)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop hk1_pos
    filter_upwards [eventually_ge_atTop (1 : ℝ), hrpow_top.eventually_ge_atTop 2] with x hx hx2
    have hx_pos : 0 < x := by linarith
    have hexp : Real.exp (-(1 / 2) * α₂ * Real.sqrt (Real.log (x ^ (k + 1)))) ≤
        Real.exp (-(1 / 2) * α * Real.sqrt ((k + 1) * Real.log x)) := by
      rw [Real.log_rpow hx_pos (k + 1)]
      refine Real.exp_le_exp.mpr ?_
      have hle : α ≤ α₂ := min_le_right _ _
      nlinarith [Real.sqrt_nonneg ((k + 1) * Real.log x)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx_pos (k + 1)) (Real.exp_pos _))]
    calc
      |(primeCountingAP (x ^ (k + 1)) m n : ℝ) -
          TauCeti.Real.logIntegral (x ^ (k + 1)) / (m.totient : ℝ)|
        ≤ C₂ * x ^ (k + 1) * Real.exp (-(1 / 2) * α₂ * Real.sqrt (Real.log (x ^ (k + 1)))) :=
          hbd₂ (x ^ (k + 1)) hx2
      _ ≤ C₂ * (x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt ((k + 1) * Real.log x))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hx_pos.le _)) hC₂.le
  refine ⟨α, hα, (hrem'.sub hE_rpow).congr_left fun x ↦ by ring⟩

/-- Degenerate `k = 0` identity: for all `x : ℝ` and `m, n : ℕ`,
`π_0(x; m, n) - π(x^(0+1); m, n) = 0`. -/
theorem primePowerSumAP_zero_sub_primeCountingAP_rpow (x : ℝ) (m n : ℕ) :
    primePowerSumAP 0 x m n - (primeCountingAP (x ^ ((0 : ℝ) + 1)) m n : ℝ) = 0 := by
  rw [zero_add, Real.rpow_one, primePowerSumAP_zero, sub_self]

/-- Unified exponential-saving error bound for prime power sums in arithmetic progressions: for
any `k > -1` and coprime `m, n : ℕ` with `0 < m`, there exists `α > 0` such that
`π_k(x; m, n) - π(x^(k+1); m, n)` is `O(x^(k+1) exp(-(1/2) α √(log x)))` when `k > 0`, and
`O(x^(k+1) exp(-(1/2) α √((k+1) log x)))` when `-1 < k ≤ 0`. -/
theorem primePowerSumAP_sub_primeCountingAP_isBigO {k : ℝ} (hk : -1 < k) {m n : ℕ}
    (hm : 0 < m) (hcop : Nat.Coprime m n) :
    ∃ α > 0,
      (fun x : ℝ ↦ primePowerSumAP k x m n - (primeCountingAP (x ^ (k + 1)) m n : ℝ))
        =O[Filter.atTop]
          (fun x : ℝ ↦
            if 0 < k then x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x))
            else x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt ((k + 1) * Real.log x))) := by
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · obtain ⟨α, hα, hO⟩ := primePowerSumAP_sub_primeCountingAP_isBigO_neg hk hk_neg hm hcop
    refine ⟨α, hα, hO.congr_right fun x ↦ ?_⟩
    simp [not_lt.mpr hk_neg.le]
  · refine ⟨1, one_pos, Asymptotics.IsBigO.of_bound 0 ?_⟩
    filter_upwards with x
    rw [primePowerSumAP_zero_sub_primeCountingAP_rpow x m n]
    simp
  · obtain ⟨α, hα, hO⟩ := primePowerSumAP_sub_primeCountingAP_isBigO_pos hk_pos hm hcop
    refine ⟨α, hα, hO.congr_right fun x ↦ ?_⟩
    simp [hk_pos]

/-- Asymptotic equivalence of prime power sums and prime counts in arithmetic progressions: for
all `k > -1` and coprime `m, n : ℕ` with `0 < m`, `π_k(x; m, n) ~ π(x^(k+1); m, n)` as `x → ∞`. -/
theorem primePowerSumAP_isEquivalent_primeCountingAP {k : ℝ} (hk : -1 < k) {m n : ℕ}
    (hm : 0 < m) (hcop : Nat.Coprime m n) :
    (fun x : ℝ ↦ primePowerSumAP k x m n) ~[Filter.atTop]
      (fun x : ℝ ↦ (primeCountingAP (x ^ (k + 1)) m n : ℝ)) := by
  have hk1 : 0 < k + 1 := by linarith
  have htot_pos : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  obtain ⟨α, hα, hbigO⟩ := primePowerSumAP_sub_primeCountingAP_isBigO hk hm hcop
  let c : ℝ := (1 / 2) * α * min 1 (Real.sqrt (k + 1))
  have hc_pos : 0 < c := by positivity
  have hO_c : (fun x : ℝ ↦ primePowerSumAP k x m n - (primeCountingAP (x ^ (k + 1)) m n : ℝ))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ (k + 1) * Real.exp (-c * Real.sqrt (Real.log x))) := by
    refine hbigO.trans (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx_pos (k + 1)) (Real.exp_pos _))]
    split_ifs
    · rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx_pos (k + 1)) (Real.exp_pos _))]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hx_pos.le _)
      have hmin : min 1 (Real.sqrt (k + 1)) ≤ 1 := min_le_left _ _
      have hle : c ≤ (1 / 2) * α := by
        dsimp only [c]
        have h1 : (1 / 2) * α * min 1 (Real.sqrt (k + 1)) ≤ (1 / 2) * α * 1 :=
          mul_le_mul_of_nonneg_left hmin (by positivity)
        linarith
      nlinarith [Real.sqrt_nonneg (Real.log x)]
    · rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx_pos (k + 1)) (Real.exp_pos _))]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hx_pos.le _)
      rw [Real.sqrt_mul hk1.le, mul_comm (Real.sqrt (k + 1)) (Real.sqrt (Real.log x))]
      have hmin : min 1 (Real.sqrt (k + 1)) ≤ Real.sqrt (k + 1) := min_le_right _ _
      have hle : c ≤ (1 / 2) * α * Real.sqrt (k + 1) := by
        dsimp only [c]
        exact mul_le_mul_of_nonneg_left hmin (by positivity)
      nlinarith [Real.sqrt_nonneg (Real.log x)]
  have ho_main : (fun x : ℝ ↦ x ^ (k + 1) * Real.exp (-c * Real.sqrt (Real.log x)))
      =o[Filter.atTop] (fun x : ℝ ↦ x ^ (k + 1) / ((m.totient : ℝ) * Real.log (x ^ (k + 1)))) := by
    let d : ℝ := (m.totient : ℝ) * (k + 1)
    have hd : 0 < d := mul_pos htot_pos hk1
    have htend_zero : Filter.Tendsto
        (fun x : ℝ ↦ d * Real.log x * Real.exp (-c * Real.sqrt (Real.log x)))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero' (g := fun x : ℝ ↦ (6 * d / c ^ 3) / Real.sqrt (Real.log x)) ?_ ?_ ?_
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
        have : 0 < Real.log x := Real.log_pos (by linarith)
        positivity
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
        have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
        set u : ℝ := Real.sqrt (Real.log x)
        have hu_pos : 0 < u := Real.sqrt_pos.mpr hlog_pos
        have hu_sq : u ^ 2 = Real.log x := Real.sq_sqrt hlog_pos.le
        have hpow : (c * u) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp (c * u) :=
          Real.pow_div_factorial_le_exp (c * u) (by positivity) 3
        have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num
        rw [hfac] at hpow
        have hexp_le : Real.exp (-c * u) ≤ 6 / (c * u) ^ 3 := by
          rw [neg_mul, Real.exp_neg, le_div_iff₀ (by positivity)]
          have h1 : (c * u) ^ 3 / 6 * Real.exp (-(c * u)) ≤ 1 := by
            calc
              (c * u) ^ 3 / 6 * Real.exp (-(c * u))
                ≤ Real.exp (c * u) * Real.exp (-(c * u)) :=
                  mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
              _ = 1 := by rw [← Real.exp_add]; simp
          rw [Real.exp_neg] at h1
          linarith
        calc
          d * Real.log x * Real.exp (-c * u)
            ≤ d * u ^ 2 * (6 / (c * u) ^ 3) := by
              rw [hu_sq]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = (6 * d / c ^ 3) / u := by
              field_simp [hc_pos.ne', hu_pos.ne']
      · exact tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx h0
      have hx_pos : 0 < x := by linarith
      have hlog_pos : 0 < Real.log (x ^ (k + 1)) := by
        rw [Real.log_rpow hx_pos]; exact mul_pos hk1 (Real.log_pos (by linarith))
      exact absurd h0 (div_pos (Real.rpow_pos_of_pos hx_pos _) (mul_pos htot_pos hlog_pos)).ne'
    · refine htend_zero.congr' ?_
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
      rw [Real.log_rpow hx_pos (k + 1)]
      dsimp only [d]
      field_simp [htot_pos.ne', hk1.ne', hlog_pos.ne', (Real.rpow_pos_of_pos hx_pos (k + 1)).ne']
  have hequiv_rpow : (fun x : ℝ ↦ (primeCountingAP (x ^ (k + 1)) m n : ℝ)) ~[Filter.atTop]
      (fun x : ℝ ↦ x ^ (k + 1) / ((m.totient : ℝ) * Real.log (x ^ (k + 1)))) :=
    (primeCountingAP_isEquivalent_div_log hm hcop).comp_tendsto (tendsto_rpow_atTop hk1)
  exact ((hO_c.trans_isLittleO ho_main).trans_isEquivalent hequiv_rpow.symm).isEquivalent

end Papers.arxiv_2309_16007
