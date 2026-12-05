module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, "A New Lower Bound in the
   $abc$ Conjecture", arXiv:2301.11056 (v1), https://arxiv.org/abs/2301.11056v1, DOI:
   https://doi.org/10.4153/S0008439523000784. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.PrimeCounting
public import TauCeti.Analysis.SpecialFunctions.LogIntegral

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import Mathlib.NumberTheory.AbelSummation
import TauCeti.NumberTheory.PrimeCounting

/-!
# Prime and Logarithmic Integral Asymptotics

Asymptotic expansions for the logarithmic integral $\mathrm{li}(x)$, the $n$-th odd prime
$p_n = \mathrm{nth}\ \mathrm{Prime}\ n$ ($n \ge 1$), and partial sums of $\log p_i$ and
$\log \log p_i$ up to $n$.

## Main declarations

- `Papers.arxiv_2301_11056.logIntegral_expansion_isBigO`: three-term asymptotic expansion
  $\mathrm{li}(x) = x / \log x + x / \log^2 x + 2x / \log^3 x + O(x / \log^4 x)$.
- `Papers.arxiv_2301_11056.primeCounting_nth_prime_sub_one`: $\pi(p_n) - 1 = n$ for $n \ge 1$.
- `Papers.arxiv_2301_11056.nth_prime_isEquivalent_mul_log`: $p_n \sim n \log n$ as $n \to \infty$.
- `Papers.arxiv_2301_11056.log_nth_prime_sub_log_sub_log_log_tendsto`:
  $\log p_n - \log n - \log \log n \to 0$ as $n \to \infty$.
- `Papers.arxiv_2301_11056.natCast_sub_logIntegral_nth_prime_isBigO`:
  $n - \mathrm{li}(p_n) = O(p_n / \log^4 p_n)$.
- `Papers.arxiv_2301_11056.sum_log_oddPrimes_isBigO`:
  $\sum_{i=1}^n \log p_i = n \log p_n - n - p_n / \log^2 p_n + O(p_n / \log^3 p_n)$.
- `Papers.arxiv_2301_11056.sum_log_log_oddPrimes_isBigO`:
  $\sum_{i=1}^n \log \log p_i = n \log \log p_n - p_n / \log^2 p_n + O(p_n / \log^3 p_n)$.

## Source correspondence

- `abc-lower-clean.tex`, Subsection 2.5, Equation (2.1):
  `Papers.arxiv_2301_11056.logIntegral_expansion_isBigO`.
- `abc-lower-clean.tex`, Subsection 2.5 & Appendix, Lemma 2.8:
  `Papers.arxiv_2301_11056.sum_log_oddPrimes_isBigO`.
- `abc-lower-clean.tex`, Subsection 2.5 & Appendix, Lemma 2.9:
  `Papers.arxiv_2301_11056.sum_log_log_oddPrimes_isBigO`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_11056

open Asymptotics Filter Finset MeasureTheory
open scoped Topology

/-! ### Elementary Growth, Derivative, and Remainder Integral Helpers -/

/-- Eventually as `x → ∞`, `(Real.log x) ^ k ≤ x ^ r` for every `k : ℕ` and `r > 0`. -/
private lemma eventually_log_pow_le_rpow (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ k ≤ x ^ r := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simpa using Real.one_le_rpow hx hr.le
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hlo := (_root_.isLittleO_log_rpow_atTop (r := r / k) (div_pos hr hk_pos)).bound
      zero_lt_one
    filter_upwards [eventually_gt_atTop (1 : ℝ), hlo] with x hx1 hbound
    have hx_pos : 0 < x := by linarith
    have hlog_nn : 0 ≤ Real.log x := (Real.log_pos hx1).le
    rw [Real.norm_eq_abs, abs_of_nonneg hlog_nn, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hx_pos _), one_mul] at hbound
    calc Real.log x ^ k
        ≤ (x ^ (r / k)) ^ k := pow_le_pow_left₀ hlog_nn hbound k
      _ = x ^ (r / (k : ℝ) * (k : ℝ)) := by
          rw [← Real.rpow_natCast (x ^ (r / (k : ℝ))), ← Real.rpow_mul hx_pos.le]
      _ = x ^ r := by rw [div_mul_cancel₀ r hk_pos.ne']

/-- Any constant is `O(x / (Real.log x) ^ k)` as `x → ∞`. -/
private lemma isBigO_const_div_log_pow (c : ℝ) (k : ℕ) :
    (fun _ : ℝ ↦ c) =O[atTop] fun x : ℝ ↦ x / Real.log x ^ k := by
  refine IsBigO.of_bound |c| ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_log_pow_le_rpow k zero_lt_one] with
    x hx1 hlog_le
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  rw [Real.rpow_one] at hlog_le
  have h1 : (1 : ℝ) ≤ x / Real.log x ^ k :=
    (one_le_div (pow_pos hlog_pos k)).mpr hlog_le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hx_pos (pow_pos hlog_pos k))]
  nlinarith [abs_nonneg c]

/-- For every `k : ℕ`, `∫ t in (2 : ℝ)..x, (Real.log t ^ k)⁻¹ = O(x / (Real.log x) ^ k)`. -/
private lemma integral_inv_log_pow_isBigO (k : ℕ) :
    (fun x : ℝ ↦ ∫ t in (2 : ℝ)..x, (Real.log t ^ k)⁻¹) =O[atTop]
      fun x : ℝ ↦ x / Real.log x ^ k := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine IsBigO.of_bound ((Real.log 2 ^ k)⁻¹ + 2 ^ k) ?_
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    eventually_log_pow_le_rpow k (by norm_num : (0 : ℝ) < 1 / 2)] with x hx4 hlog_sq
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have h2_sqrt : 2 ≤ Real.sqrt x := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx4
  have hsqrt_le : Real.sqrt x ≤ x := by
    calc Real.sqrt x ≤ Real.sqrt (x * x) := Real.sqrt_le_sqrt (by nlinarith)
      _ = x := Real.sqrt_mul_self hx_pos.le
  rw [← Real.sqrt_eq_rpow] at hlog_sq
  have hsplit : (∫ t in (2 : ℝ)..x, (Real.log t ^ k)⁻¹) =
      (∫ t in (2 : ℝ)..Real.sqrt x, (Real.log t ^ k)⁻¹) +
        ∫ t in Real.sqrt x..x, (Real.log t ^ k)⁻¹ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (TauCeti.Real.intervalIntegrable_inv_log_pow k one_lt_two (by linarith))
      (TauCeti.Real.intervalIntegrable_inv_log_pow k (by linarith) (by linarith))).symm
  have hb1 : ∫ t in (2 : ℝ)..Real.sqrt x, (Real.log t ^ k)⁻¹ ≤
      (Real.log 2 ^ k)⁻¹ * (x / Real.log x ^ k) := by
    have h1 := TauCeti.Real.integral_inv_log_pow_le k one_lt_two h2_sqrt
    have h2 : Real.sqrt x ≤ x / Real.log x ^ k := by
      rw [le_div_iff₀ (pow_pos hlogx_pos k)]
      calc Real.sqrt x * Real.log x ^ k
          ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left hlog_sq hsqrt_pos.le
        _ = x := Real.mul_self_sqrt hx_pos.le
    calc ∫ t in (2 : ℝ)..Real.sqrt x, (Real.log t ^ k)⁻¹
        ≤ (Real.sqrt x - 2) / Real.log 2 ^ k := h1
      _ ≤ Real.sqrt x / Real.log 2 ^ k := by gcongr; linarith
      _ ≤ (x / Real.log x ^ k) / Real.log 2 ^ k := by gcongr
      _ = (Real.log 2 ^ k)⁻¹ * (x / Real.log x ^ k) := by ring
  have hb2 : ∫ t in Real.sqrt x..x, (Real.log t ^ k)⁻¹ ≤ 2 ^ k * (x / Real.log x ^ k) := by
    have h1 := TauCeti.Real.integral_inv_log_pow_le k (by linarith : 1 < Real.sqrt x) hsqrt_le
    rw [Real.log_sqrt hx_pos.le, div_pow, div_div_eq_mul_div] at h1
    refine h1.trans ?_
    have hsub : (x - Real.sqrt x) * 2 ^ k ≤ 2 ^ k * x := by
      nlinarith [Real.sqrt_nonneg x, pow_pos (by norm_num : (0 : ℝ) < 2) k]
    calc (x - Real.sqrt x) * 2 ^ k / Real.log x ^ k
        ≤ (2 ^ k * x) / Real.log x ^ k :=
          div_le_div_of_nonneg_right hsub (pow_nonneg hlogx_pos.le k)
      _ = 2 ^ k * (x / Real.log x ^ k) := by ring
  have hnn := TauCeti.Real.integral_inv_log_pow_nonneg k one_lt_two (by linarith : (2 : ℝ) ≤ x)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs,
    abs_of_pos (div_pos hx_pos (pow_pos hlogx_pos k)), hsplit]
  linarith

/-- Derivative of `u ↦ u / (Real.log u) ^ k` for `1 < t`. -/
private lemma hasDerivAt_div_log_pow (k : ℕ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ u / Real.log u ^ k)
      ((Real.log t ^ k)⁻¹ - (k : ℝ) * (Real.log t ^ (k + 1))⁻¹) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlogt : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  cases k with
  | zero =>
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, sub_zero, inv_one]
    exact hasDerivAt_id t
  | succ k =>
    have hd := (hasDerivAt_id t).div ((Real.hasDerivAt_log ht0).pow (k + 1))
      (pow_ne_zero (k + 1) hlogt)
    refine hd.congr_deriv ?_
    dsimp only [Pi.pow_apply, id_eq]
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [ht0, hlogt]

/-! ### Equation (2.1): Asymptotic Expansion of `logIntegral` -/

/-- Three-term asymptotic expansion of the logarithmic integral:
`TauCeti.Real.logIntegral x = x / Real.log x + x / Real.log x ^ 2 + 2 * x / Real.log x ^ 3 +
O(x / Real.log x ^ 4)` as `x → ∞`. -/
theorem logIntegral_expansion_isBigO :
    (fun x : ℝ ↦ TauCeti.Real.logIntegral x -
      (x / Real.log x + x / Real.log x ^ 2 + 2 * x / Real.log x ^ 3)) =O[Filter.atTop]
      fun x : ℝ ↦ x / Real.log x ^ 4 := by
  let F : ℝ → ℝ := fun u ↦ u / Real.log u + u / Real.log u ^ 2 + 2 * u / Real.log u ^ 3
  have hid : ∀ x : ℝ, 2 ≤ x →
      TauCeti.Real.logIntegral x - F x =
        6 * (∫ t in (2 : ℝ)..x, (Real.log t ^ 4)⁻¹) - F 2 := by
    intro x hx
    have hx1 : (1 : ℝ) < x := by linarith
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume 2 x := by
      simpa using TauCeti.Real.intervalIntegrable_inv_log_pow 1 one_lt_two hx1
    have hint4 : IntervalIntegrable (fun t : ℝ ↦ 6 * (Real.log t ^ 4)⁻¹) volume 2 x :=
      (TauCeti.Real.intervalIntegrable_inv_log_pow 4 one_lt_two hx1).const_mul 6
    have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
        HasDerivAt F ((Real.log t)⁻¹ - 6 * (Real.log t ^ 4)⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht1 : 1 < t := by linarith [ht.1]
      have hd1 : HasDerivAt (fun u : ℝ ↦ u / Real.log u)
          ((Real.log t ^ 1)⁻¹ - (1 : ℝ) * (Real.log t ^ 2)⁻¹) t := by
        simpa only [pow_one, Nat.cast_one] using hasDerivAt_div_log_pow 1 ht1
      have hd2 : HasDerivAt (fun u : ℝ ↦ u / Real.log u ^ 2)
          ((Real.log t ^ 2)⁻¹ - (2 : ℝ) * (Real.log t ^ 3)⁻¹) t := by
        simpa only [Nat.cast_ofNat] using hasDerivAt_div_log_pow 2 ht1
      have hd3 : HasDerivAt (fun u : ℝ ↦ 2 * u / Real.log u ^ 3)
          (2 * ((Real.log t ^ 3)⁻¹ - (3 : ℝ) * (Real.log t ^ 4)⁻¹)) t := by
        simpa only [mul_div_assoc, Nat.cast_ofNat] using (hasDerivAt_div_log_pow 3 ht1).const_mul 2
      dsimp only [F]
      refine ((hd1.add hd2).add hd3).congr_deriv ?_
      simp only [pow_one]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint4)
    rw [intervalIntegral.integral_sub hint1 hint4, intervalIntegral.integral_const_mul,
      ← TauCeti.Real.logIntegral_def] at hftc
    linarith
  have hmain : (fun x : ℝ ↦ 6 * (∫ t in (2 : ℝ)..x, (Real.log t ^ 4)⁻¹) - F 2) =O[atTop]
      fun x : ℝ ↦ x / Real.log x ^ 4 :=
    ((integral_inv_log_pow_isBigO 4).const_mul_left 6).sub (isBigO_const_div_log_pow (F 2) 4)
  refine hmain.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  exact (hid x hx).symm

/-- Remainder integral
`∫ t in 2..x, (Real.log t ^ 2)⁻¹ = x / Real.log x ^ 2 + O(x / Real.log x ^ 3)`. -/
private lemma integral_inv_log_sq_expansion_isBigO :
    (fun x : ℝ ↦ (∫ t in (2 : ℝ)..x, (Real.log t ^ 2)⁻¹) - x / Real.log x ^ 2) =O[atTop]
      fun x : ℝ ↦ x / Real.log x ^ 3 := by
  have h4_le_3 : (fun x : ℝ ↦ x / Real.log x ^ 4) =O[atTop] fun x : ℝ ↦ x / Real.log x ^ 3 := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog_ge1 : 1 ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos 1) hx
      rwa [Real.log_exp] at h
    have hlog_pos : 0 < Real.log x := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hx_pos (pow_pos hlog_pos 4)),
      Real.norm_eq_abs, abs_of_pos (div_pos hx_pos (pow_pos hlog_pos 3)), one_mul, pow_succ]
    exact div_le_div_of_nonneg_left hx_pos.le (pow_pos hlog_pos 3)
      (le_mul_of_one_le_right (pow_nonneg hlog_pos.le 3) hlog_ge1)
  have hli_sub := logIntegral_expansion_isBigO.trans h4_le_3
  have htwo : (fun x : ℝ ↦ 2 * x / Real.log x ^ 3) =O[atTop] fun x : ℝ ↦ x / Real.log x ^ 3 := by
    simpa [mul_div_assoc] using
      (isBigO_refl (fun x : ℝ ↦ x / Real.log x ^ 3) atTop).const_mul_left 2
  have hcomb := (hli_sub.add htwo).add (isBigO_const_div_log_pow (2 / Real.log 2) 3)
  refine hcomb.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [TauCeti.Real.logIntegral_eq_div_log_sub_add hx]
  ring

/-! ### Odd Prime Sequence Asymptotics -/

/-- `Nat.nth Nat.Prime n` tends to `∞` as `n → ∞` when cast to `ℝ`. -/
private lemma tendsto_natCast_nth_prime_atTop :
    Tendsto (fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop

/-- Transfer a `C * x / (Real.log x) ^ k` error bound on `[2, ∞)` to `Nat.nth Nat.Prime n`. -/
private lemma isBigO_nth_prime_of_bound {f : ℝ → ℝ} (k : ℕ)
    (hf : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → |f x| ≤ C * x / Real.log x ^ k) :
    (fun n : ℕ ↦ f (Nat.nth Nat.Prime n)) =O[atTop]
      fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ k := by
  obtain ⟨C, _, hC⟩ := hf
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp_ge3 : 3 ≤ Nat.nth Nat.Prime n := by linarith [Nat.add_two_le_nth_prime n]
  have hp_ge2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast (by omega : 2 ≤ _)
  have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (Nat.nth Nat.Prime n) := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hp_pos (pow_pos hlog_pos k))]
  exact (hC (Nat.nth Nat.Prime n) hp_ge2).trans_eq (mul_div_assoc C _ _)

/-- For `1 ≤ n`, `Nat.nth Nat.Prime n` is the `n`-th odd prime, so `π(p_n) - 1 = n`. -/
theorem primeCounting_nth_prime_sub_one (n : ℕ) (hn : 1 ≤ n) :
    Nat.primeCounting (Nat.nth Nat.Prime n) - 1 = n := by
  have hpos : 1 ≤ n + 1 := Nat.le_succ_of_le hn
  rw [Nat.primeCounting_nth_prime]
  omega

/-- The `n`-th prime is asymptotically equivalent to `n * Real.log n`. -/
theorem nth_prime_isEquivalent_mul_log :
    (fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ)) ~[Filter.atTop] fun n : ℕ ↦ (n : ℝ) * Real.log n := by
  have hp_tendsto : Tendsto (fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
    tendsto_natCast_nth_prime_atTop
  have hlogp_tendsto : Tendsto (fun n : ℕ ↦ Real.log (Nat.nth Nat.Prime n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hp_tendsto
  -- Step 1: `(n + 1) * log p_n / p_n → 1` from `π(p_n) = p_n / log p_n + O(p_n / log^2 p_n)`.
  obtain ⟨C, hC_pos, hC⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  have hstep1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * Real.log (Nat.nth Nat.Prime n) /
      (Nat.nth Nat.Prime n : ℝ)) atTop (𝓝 1) := by
    have hzero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * Real.log (Nat.nth Nat.Prime n) /
        (Nat.nth Nat.Prime n : ℝ) - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (tendsto_const_nhds.div_atTop hlogp_tendsto : Tendsto (fun n : ℕ ↦
          C / Real.log (Nat.nth Nat.Prime n)) atTop (𝓝 0))
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hp_ge3 : 3 ≤ Nat.nth Nat.Prime n := by linarith [Nat.add_two_le_nth_prime n]
      have hp_ge2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast (by omega : 2 ≤ _)
      have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime n : ℝ) := by linarith
      have hlog_pos : 0 < Real.log (Nat.nth Nat.Prime n) := Real.log_pos (by linarith)
      have hpi := hC (Nat.nth Nat.Prime n) hp_ge2
      rw [Nat.floor_natCast, Nat.primeCounting_nth_prime, Nat.cast_add, Nat.cast_one] at hpi
      have heq : ((n : ℝ) + 1) * Real.log (Nat.nth Nat.Prime n) / (Nat.nth Nat.Prime n : ℝ) - 1 =
          (((n : ℝ) + 1) - (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n)) /
            ((Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n)) := by
        field_simp [hp_pos.ne', hlog_pos.ne']
      rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos (div_pos hp_pos hlog_pos)]
      calc |((n : ℝ) + 1) - (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n)| /
              ((Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n))
          ≤ (C * (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 2) /
              ((Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n)) :=
            div_le_div_of_nonneg_right hpi (div_pos hp_pos hlog_pos).le
        _ = C / Real.log (Nat.nth Nat.Prime n) := by
            rw [sq]; field_simp [hp_pos.ne', hlog_pos.ne']
    simpa using hzero.add (tendsto_const_nhds (x := (1 : ℝ)))
  -- Step 2: `n / (n + 1) → 1`, so `n * log p_n / p_n → 1`.
  have hn_ratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have hzero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp [hpos.ne']
    ring
  have hstep2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (Nat.nth Nat.Prime n) /
      (Nat.nth Nat.Prime n : ℝ)) atTop (𝓝 1) := by
    have hmul := hn_ratio.mul hstep1
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp [hpos.ne']
  -- Step 3: Taking logs and dividing by `log p_n` gives `log n / log p_n → 1`.
  have hlog_ratio : Tendsto (fun n : ℕ ↦ Real.log n / Real.log (Nat.nth Nat.Prime n))
      atTop (𝓝 1) := by
    have hlog_lim : Tendsto (fun n : ℕ ↦
        Real.log ((n : ℝ) * Real.log (Nat.nth Nat.Prime n) / (Nat.nth Nat.Prime n : ℝ)))
        atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hstep2
      rw [Real.log_one] at h
      exact h
    have hdiv_lim : Tendsto (fun n : ℕ ↦
        Real.log ((n : ℝ) * Real.log (Nat.nth Nat.Prime n) / (Nat.nth Nat.Prime n : ℝ)) /
          Real.log (Nat.nth Nat.Prime n)) atTop (𝓝 0) := by
      simpa using hlog_lim.div_atTop hlogp_tendsto
    have hloglog : Tendsto (fun n : ℕ ↦
        Real.log (Real.log (Nat.nth Nat.Prime n)) / Real.log (Nat.nth Nat.Prime n))
        atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlogp_tendsto
    have hcomb : Tendsto (fun n : ℕ ↦
        Real.log ((n : ℝ) * Real.log (Nat.nth Nat.Prime n) / (Nat.nth Nat.Prime n : ℝ)) /
          Real.log (Nat.nth Nat.Prime n) -
        Real.log (Real.log (Nat.nth Nat.Prime n)) / Real.log (Nat.nth Nat.Prime n) + 1)
        atTop (𝓝 1) := by
      simpa using (hdiv_lim.sub hloglog).add (tendsto_const_nhds (x := (1 : ℝ)))
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hp_ge3 : 3 ≤ Nat.nth Nat.Prime n := by linarith [Nat.add_two_le_nth_prime n]
    have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime n : ℝ) := by positivity
    have hlogp_pos : 0 < Real.log (Nat.nth Nat.Prime n) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < _))
    rw [Real.log_div (mul_pos hn_pos hlogp_pos).ne' hp_pos.ne',
      Real.log_mul hn_pos.ne' hlogp_pos.ne']
    field_simp [hlogp_pos.ne']
    ring
  -- Step 4: Multiply `n * log p_n / p_n → 1` by `log n / log p_n → 1` and invert.
  have hprod : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log n / (Nat.nth Nat.Prime n : ℝ))
      atTop (𝓝 1) := by
    have hmul := hstep2.mul hlog_ratio
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hp_ge3 : 3 ≤ Nat.nth Nat.Prime n := by linarith [Nat.add_two_le_nth_prime n]
    have hlogp_pos : 0 < Real.log (Nat.nth Nat.Prime n) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < _))
    field_simp [hlogp_pos.ne']
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact (mul_pos hn_pos hlogn_pos).ne'
  · have hinv := hprod.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n _
    rw [Pi.div_apply, inv_div]

/-- `Real.log (Nat.nth Nat.Prime n) - Real.log n - Real.log (Real.log n) → 0` as `n → ∞`. -/
theorem log_nth_prime_sub_log_sub_log_log_tendsto :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.log (Nat.nth Nat.Prime n) - Real.log n - Real.log (Real.log n))
      Filter.atTop (nhds 0) := by
  have hratio : Tendsto (fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / ((n : ℝ) * Real.log n))
      atTop (𝓝 1) := by
    refine (isEquivalent_iff_tendsto_one ?_).mp nth_prime_isEquivalent_mul_log
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact (mul_pos hn_pos hlogn_pos).ne'
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  rw [Real.log_one] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hp_ge3 : 3 ≤ Nat.nth Nat.Prime n := by linarith [Nat.add_two_le_nth_prime n]
  have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime n : ℝ) := by positivity
  dsimp only [Function.comp_def]
  rw [Real.log_div hp_pos.ne' (mul_pos hn_pos hlogn_pos).ne',
    Real.log_mul hn_pos.ne' hlogn_pos.ne']
  ring

/-- Error between `n` and `TauCeti.Real.logIntegral (Nat.nth Nat.Prime n)` is
`O(p_n / log^4 p_n)`. -/
theorem natCast_sub_logIntegral_nth_prime_isBigO :
    (fun n : ℕ ↦ (n : ℝ) - TauCeti.Real.logIntegral (Nat.nth Nat.Prime n)) =O[Filter.atTop]
      fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 4 := by
  have h1 : (fun n : ℕ ↦ ((n : ℝ) + 1) - TauCeti.Real.logIntegral (Nat.nth Nat.Prime n)) =O[atTop]
      fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 4 := by
    have h := isBigO_nth_prime_of_bound 4
      (Chebyshev.exists_abs_primeCounting_sub_integral_inv_log_le 4)
    refine h.congr' ?_ EventuallyEq.rfl
    filter_upwards with n
    rw [Nat.floor_natCast, Nat.primeCounting_nth_prime, Nat.cast_add, Nat.cast_one,
      ← TauCeti.Real.logIntegral_def]
  have hconst : (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop]
      fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 4 :=
    (isBigO_const_div_log_pow 1 4).comp_tendsto tendsto_natCast_nth_prime_atTop
  refine (h1.sub hconst).congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  ring

/-! ### Lemma 2.8: Sum of `log p_i` over Odd Primes -/

/-- Exact relation between the sum of `log p_i` over the first `n` odd primes and
`Chebyshev.theta`. -/
private lemma sum_Icc_log_nth_prime (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, Real.log (Nat.nth Nat.Prime i) =
      Chebyshev.theta (Nat.nth Nat.Prime n) - Real.log 2 := by
  have htheta : Chebyshev.theta (Nat.nth Nat.Prime n) =
      ∑ k ∈ Finset.range (n + 1), Real.log (Nat.nth Nat.Prime k) := by
    rw [Chebyshev.theta_eq_sum_primesLE, Nat.floor_natCast,
      Nat.sum_primesLE_eq_sum_range_nth, Nat.primeCounting_nth_prime]
  rw [htheta, Finset.sum_range_succ', Nat.nth_prime_zero_eq_two, Nat.cast_ofNat,
    add_sub_cancel_right]
  refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact congrArg (fun k : ℕ ↦ Real.log (Nat.nth Nat.Prime k)) (by omega)

/-- Lemma 2.8:
`∑ i ∈ Finset.Icc 1 n, Real.log p_i = n * Real.log p_n - n - p_n / Real.log p_n ^ 2 +
O(p_n / Real.log p_n ^ 3)`. -/
theorem sum_log_oddPrimes_isBigO :
    (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, Real.log (Nat.nth Nat.Prime i)) -
      ((n : ℝ) * Real.log (Nat.nth Nat.Prime n) - (n : ℝ) -
        (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 2)) =O[Filter.atTop]
      fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3 := by
  have hp_tendsto : Tendsto (fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
    tendsto_natCast_nth_prime_atTop
  -- First show `(n : ℝ) - (p_n / log p_n + p_n / log^2 p_n + 2 * p_n / log^3 p_n) =`
  -- `O(p_n / log^4 p_n)`.
  have hn_exp : (fun n : ℕ ↦ (n : ℝ) -
      ((Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) +
        (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 2 +
        2 * (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3)) =O[atTop]
      fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 4 := by
    refine (natCast_sub_logIntegral_nth_prime_isBigO.add
      (logIntegral_expansion_isBigO.comp_tendsto hp_tendsto)).congr' ?_ EventuallyEq.rfl
    filter_upwards with n
    dsimp only [Function.comp_def]
    ring
  -- Multiply by `log p_n`:
  -- `n * log p_n - (p_n + p_n / log p_n + 2 * p_n / log^2 p_n) = O(p_n / log^3 p_n)`.
  have hn_log_exp : (fun n : ℕ ↦ (n : ℝ) * Real.log (Nat.nth Nat.Prime n) -
      ((Nat.nth Nat.Prime n : ℝ) +
        (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) +
        2 * (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 2)) =O[atTop]
      fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3 := by
    obtain ⟨C, hC⟩ := hn_exp.bound
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 1, hC] with n hn hbound
    have hp_ge3 : 3 ≤ Nat.nth Nat.Prime n := by linarith [Nat.add_two_le_nth_prime n]
    have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (Nat.nth Nat.Prime n) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < _))
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (div_pos hp_pos (pow_pos hlog_pos 4))] at hbound
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (div_pos hp_pos (pow_pos hlog_pos 3))]
    have hid : (n : ℝ) * Real.log (Nat.nth Nat.Prime n) -
        ((Nat.nth Nat.Prime n : ℝ) +
          (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) +
          2 * (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 2) =
        ((n : ℝ) - ((Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) +
          (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 2 +
          2 * (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3)) *
          Real.log (Nat.nth Nat.Prime n) := by
      rw [pow_succ, pow_succ]
      field_simp [hlog_pos.ne']
    rw [hid, abs_mul, abs_of_pos hlog_pos]
    calc |(n : ℝ) - ((Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) +
            (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 2 +
            2 * (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3)| *
          Real.log (Nat.nth Nat.Prime n)
        ≤ (C * ((Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 4)) *
            Real.log (Nat.nth Nat.Prime n) :=
          mul_le_mul_of_nonneg_right hbound hlog_pos.le
      _ = C * ((Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3) := by
          rw [pow_succ]; field_simp [hlog_pos.ne']
  -- Also `n - (p_n / log p_n + p_n / log^2 p_n) = O(p_n / log^3 p_n)`.
  have hn_short : (fun n : ℕ ↦ (n : ℝ) -
      ((Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) +
        (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 2)) =O[atTop]
      fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3 := by
    have h4_le_3_real : (fun x : ℝ ↦ x / Real.log x ^ 4) =O[atTop]
        fun x : ℝ ↦ x / Real.log x ^ 3 := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
      have hlog_ge1 : 1 ≤ Real.log x := by
        have h := Real.log_le_log (Real.exp_pos 1) hx
        rwa [Real.log_exp] at h
      have hlog_pos : 0 < Real.log x := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (div_pos hx_pos (pow_pos hlog_pos 4)),
        Real.norm_eq_abs, abs_of_pos (div_pos hx_pos (pow_pos hlog_pos 3)), one_mul, pow_succ]
      exact div_le_div_of_nonneg_left hx_pos.le (pow_pos hlog_pos 3)
        (le_mul_of_one_le_right (pow_nonneg hlog_pos.le 3) hlog_ge1)
    have h4_le_3 := h4_le_3_real.comp_tendsto hp_tendsto
    have htwo : (fun n : ℕ ↦ 2 * (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3)
        =O[atTop] fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3 := by
      simpa [mul_div_assoc] using (isBigO_refl (fun n : ℕ ↦
        (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3) atTop).const_mul_left 2
    refine ((hn_exp.trans h4_le_3).add htwo).congr' ?_ EventuallyEq.rfl
    filter_upwards with n
    ring
  -- Combine with `Chebyshev.theta p_n - p_n = O(p_n / log^3 p_n)` and
  -- `-log 2 = O(p_n / log^3 p_n)`.
  have htheta_err := isBigO_nth_prime_of_bound 3 (Chebyshev.exists_abs_theta_sub_self_le 3)
  have hconst : (fun _ : ℕ ↦ Real.log 2) =O[atTop]
      fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3 :=
    (isBigO_const_div_log_pow (Real.log 2) 3).comp_tendsto hp_tendsto
  refine (((htheta_err.sub hconst).sub hn_log_exp).add hn_short).congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  rw [sum_Icc_log_nth_prime]
  ring

/-! ### Lemma 2.9: Sum of `log log p_i` over Odd Primes via Abel Summation -/

/-- Indicator function of odd primes (`1` if `k.Prime ∧ 3 ≤ k`, `0` otherwise). -/
private noncomputable def oddPrimeIndicator (k : ℕ) : ℝ :=
  if k.Prime ∧ 3 ≤ k then 1 else 0

/-- Partial sum of `oddPrimeIndicator` up to `m ≥ 2` is `π(m) - 1`. -/
private lemma sum_Icc_oddPrimeIndicator {m : ℕ} (hm : 2 ≤ m) :
    ∑ k ∈ Finset.Icc 0 m, oddPrimeIndicator k = (Nat.primeCounting m : ℝ) - 1 := by
  have hsum : ∑ k ∈ Finset.Icc 0 m, oddPrimeIndicator k =
      (((Finset.Icc 0 m).filter (fun k ↦ k.Prime ∧ 3 ≤ k)).card : ℝ) := by
    simp [oddPrimeIndicator, Finset.sum_boole]
  have hset : (Finset.Icc 0 m).filter (fun k ↦ k.Prime ∧ 3 ≤ k) = (Nat.primesLE m).erase 2 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase, Nat.mem_primesLE]
    refine ⟨fun ⟨⟨_, hkm⟩, hp, hk3⟩ ↦ ⟨by omega, hkm, hp⟩, fun ⟨hk2, hkm, hp⟩ ↦ ?_⟩
    have hk_two_le := hp.two_le
    exact ⟨⟨Nat.zero_le k, hkm⟩, hp, by omega⟩
  have h2mem : 2 ∈ Nat.primesLE m := Nat.mem_primesLE.mpr ⟨hm, Nat.prime_two⟩
  have hpi_ge1 : 1 ≤ Nat.primeCounting m := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_pos.mpr ⟨2, h2mem⟩
  rw [hsum, hset, Finset.card_erase_of_mem h2mem, Nat.primesLE_card_eq_primeCounting,
    Nat.cast_sub hpi_ge1, Nat.cast_one]

/-- Abel summation identity for `∑ i ∈ Finset.Icc 1 n, Real.log (Real.log p_i)` (`1 ≤ n`). -/
private lemma sum_Icc_log_log_nth_prime {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, Real.log (Real.log (Nat.nth Nat.Prime i)) =
      (n : ℝ) * Real.log (Real.log (Nat.nth Nat.Prime n)) -
        ∫ t in (2 : ℝ)..(Nat.nth Nat.Prime n : ℝ),
          ((Nat.primeCounting ⌊t⌋₊ : ℝ) - 1) / (t * Real.log t) := by
  set p : ℕ := Nat.nth Nat.Prime n
  have hp_ge3 : 3 ≤ p := by dsimp only [p]; linarith [Nat.add_two_le_nth_prime n]
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 ≤ p)
  have hc0 : oddPrimeIndicator 0 = 0 := by simp [oddPrimeIndicator]
  have hc1 : oddPrimeIndicator 1 = 0 := by simp [oddPrimeIndicator]
  have hf_diff : ∀ t ∈ Set.Icc (2 : ℝ) (p : ℝ),
      DifferentiableAt ℝ (fun u : ℝ ↦ Real.log (Real.log u)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact ((Real.hasDerivAt_log hlogt).comp t (Real.hasDerivAt_log ht0)).differentiableAt
  have hderiv_eq : ∀ t ∈ Set.Icc (2 : ℝ) (p : ℝ),
      deriv (fun u : ℝ ↦ Real.log (Real.log u)) t = (t * Real.log t)⁻¹ := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact (((Real.hasDerivAt_log hlogt).comp t (Real.hasDerivAt_log ht0)).deriv).trans
      (by simp [mul_inv_rev, mul_comm])
  have hf_int : IntegrableOn (deriv (fun u : ℝ ↦ Real.log (Real.log u)))
      (Set.Icc (2 : ℝ) (p : ℝ)) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (t * Real.log t)⁻¹) (Set.Icc (2 : ℝ) (p : ℝ)) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ((continuousAt_id.mul (Real.continuousAt_log ht0)).inv₀
        (mul_ne_zero ht0 hlogt)).continuousWithinAt
    exact hcont.integrableOn_Icc.congr_fun
      (fun t ht ↦ (hderiv_eq t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ oddPrimeIndicator hc0 hc1 (p : ℝ) hf_diff hf_int
  rw [Nat.floor_natCast] at habel
  -- Simplify LHS of Abel summation to `∑ i ∈ Icc 1 n, log (log p_i)`.
  have hlhs : ∑ k ∈ Finset.Icc 0 p, Real.log (Real.log k) * oddPrimeIndicator k =
      ∑ i ∈ Finset.Icc 1 n, Real.log (Real.log (Nat.nth Nat.Prime i)) := by
    have h1 : ∑ k ∈ Finset.Icc 0 p, Real.log (Real.log k) * oddPrimeIndicator k =
        ∑ q ∈ Nat.primesLE p, if 3 ≤ q then Real.log (Real.log q) else 0 := by
      rw [Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hp : k.Prime <;> by_cases h3 : 3 ≤ k <;> simp [oddPrimeIndicator, hp, h3]
    rw [h1, Nat.sum_primesLE_eq_sum_range_nth]
    dsimp only [p]
    rw [Nat.primeCounting_nth_prime, Finset.sum_range_succ', Nat.nth_prime_zero_eq_two]
    have h23 : ¬ (3 ≤ 2) := by decide
    simp only [h23, ↓reduceIte, add_zero]
    refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ fun i hi ↦ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ h
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · have hi3 : 3 ≤ Nat.nth Nat.Prime (i + 1) := by linarith [Nat.add_two_le_nth_prime (i + 1)]
      simp [hi3]
  -- Simplify boundary term `log (log p) * ∑_{k ≤ p} c k = n * log (log p)`.
  have hbnd : Real.log (Real.log (p : ℝ)) * ∑ k ∈ Finset.Icc 0 p, oddPrimeIndicator k =
      (n : ℝ) * Real.log (Real.log (p : ℝ)) := by
    rw [sum_Icc_oddPrimeIndicator (by omega : 2 ≤ p)]
    dsimp only [p]
    rw [Nat.primeCounting_nth_prime, Nat.cast_add, Nat.cast_one]
    ring
  -- Simplify integral term on `Set.Ioc 2 p` to interval integral `2..p`.
  have hint : (∫ t in Set.Ioc (2 : ℝ) (p : ℝ),
        deriv (fun u : ℝ ↦ Real.log (Real.log u)) t *
          ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, oddPrimeIndicator k) =
      ∫ t in (2 : ℝ)..(p : ℝ), ((Nat.primeCounting ⌊t⌋₊ : ℝ) - 1) / (t * Real.log t) := by
    rw [← intervalIntegral.integral_of_le hp_ge2]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hp_ge2] at ht
    have hfl2 : 2 ≤ ⌊t⌋₊ := Nat.le_floor ht.1
    rw [hderiv_eq t ht, sum_Icc_oddPrimeIndicator hfl2, div_eq_inv_mul]
  rw [hlhs, hbnd, hint] at habel
  exact habel

/-- Weighted error integral estimate:
`∫ t in 2..x, ((π(⌊t⌋₊) - 1) / (t * log t)) = x / log^2 x + O(x / log^3 x)`. -/
private lemma integral_primeCounting_sub_one_div_mul_log_isBigO :
    (fun x : ℝ ↦ (∫ t in (2 : ℝ)..x, ((Nat.primeCounting ⌊t⌋₊ : ℝ) - 1) / (t * Real.log t)) -
      x / Real.log x ^ 2) =O[atTop]
      fun x : ℝ ↦ x / Real.log x ^ 3 := by
  obtain ⟨C₁, hC₁, hpi⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  -- Bound `1 ≤ C₂ * t / log^2 t` for all `t ≥ 2`.
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (eventually_log_pow_le_rpow 2 zero_lt_one)
  set T₀ : ℝ := max 2 X₀
  have hT₀_ge2 : 2 ≤ T₀ := le_max_left _ _
  have hlogT₀_pos : 0 < Real.log T₀ := Real.log_pos (by linarith)
  set C₂ : ℝ := max 1 (Real.log T₀ ^ 2 / 2)
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1_le : ∀ t : ℝ, 2 ≤ t → 1 ≤ C₂ * t / Real.log t ^ 2 := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    rw [one_le_div (pow_pos hlogt_pos 2)]
    rcases le_or_gt T₀ t with hge | hlt
    · have h := hX₀ t ((le_max_right 2 X₀).trans hge)
      rw [Real.rpow_one] at h
      calc Real.log t ^ 2 ≤ 1 * t := by simpa using h
        _ ≤ C₂ * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht_pos.le
    · have hlog_le : Real.log t ^ 2 ≤ Real.log T₀ ^ 2 :=
        pow_le_pow_left₀ hlogt_pos.le (Real.log_le_log ht_pos hlt.le) 2
      calc Real.log t ^ 2 ≤ (Real.log T₀ ^ 2 / 2) * 2 := by ring_nf; exact hlog_le
        _ ≤ C₂ * t := mul_le_mul (le_max_right _ _) ht zero_le_two hC₂_pos.le
  -- Bound `|∫_2^x ((π(⌊t⌋₊) - 1) / (t * log t)) - ∫_2^x (log t ^ 2)⁻¹|`
  -- `≤ (C₁ + C₂) * ∫_2^x (log t ^ 3)⁻¹`.
  have hdiff_int : (fun x : ℝ ↦
      (∫ t in (2 : ℝ)..x, ((Nat.primeCounting ⌊t⌋₊ : ℝ) - 1) / (t * Real.log t)) -
        ∫ t in (2 : ℝ)..x, (Real.log t ^ 2)⁻¹) =O[atTop]
      fun x : ℝ ↦ x / Real.log x ^ 3 := by
    have hcube := (integral_inv_log_pow_isBigO 3).const_mul_left (C₁ + C₂)
    obtain ⟨M, hM⟩ := hcube.bound
    refine IsBigO.of_bound M ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ), hM] with x hx hM_x
    have hx1 : (1 : ℝ) < x := by linarith
    have hint_inv2 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t ^ 2)⁻¹) volume 2 x :=
      TauCeti.Real.intervalIntegrable_inv_log_pow 2 one_lt_two hx1
    have hint_inv3 : IntervalIntegrable (fun t : ℝ ↦ (C₁ + C₂) * (Real.log t ^ 3)⁻¹) volume 2 x :=
      (TauCeti.Real.intervalIntegrable_inv_log_pow 3 one_lt_two hx1).const_mul (C₁ + C₂)
    have hint_pi : IntervalIntegrable
        (fun t : ℝ ↦ ((Nat.primeCounting ⌊t⌋₊ : ℝ) - 1) / (t * Real.log t)) volume 2 x := by
      have hmono : Monotone (fun t : ℝ ↦ (Nat.primeCounting ⌊t⌋₊ : ℝ) - 1) :=
        fun a b hab ↦ sub_le_sub_right
          (Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono hab))) 1
      have hcont : ContinuousOn (fun t : ℝ ↦ (t * Real.log t)⁻¹) (Set.uIcc 2 x) := by
        rw [Set.uIcc_of_le hx]
        intro t ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
        exact ((continuousAt_id.mul (Real.continuousAt_log ht0)).inv₀
          (mul_ne_zero ht0 hlogt)).continuousWithinAt
      simpa only [div_eq_mul_inv] using (hmono.intervalIntegrable).mul_continuousOn hcont
    have hsub : (∫ t in (2 : ℝ)..x, ((Nat.primeCounting ⌊t⌋₊ : ℝ) - 1) / (t * Real.log t)) -
        (∫ t in (2 : ℝ)..x, (Real.log t ^ 2)⁻¹) =
        ∫ t in (2 : ℝ)..x,
          (((Nat.primeCounting ⌊t⌋₊ : ℝ) - 1) / (t * Real.log t) - (Real.log t ^ 2)⁻¹) :=
      (intervalIntegral.integral_sub hint_pi hint_inv2).symm
    have hpt : ∀ t ∈ Set.Icc (2 : ℝ) x,
        |((Nat.primeCounting ⌊t⌋₊ : ℝ) - 1) / (t * Real.log t) - (Real.log t ^ 2)⁻¹| ≤
          (C₁ + C₂) * (Real.log t ^ 3)⁻¹ := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have heq : ((Nat.primeCounting ⌊t⌋₊ : ℝ) - 1) / (t * Real.log t) - (Real.log t ^ 2)⁻¹ =
          (((Nat.primeCounting ⌊t⌋₊ : ℝ) - t / Real.log t) - 1) / (t * Real.log t) := by
        rw [sq]
        field_simp [ht_pos.ne', hlogt_pos.ne']
        ring
      rw [heq, abs_div, abs_of_pos (mul_pos ht_pos hlogt_pos)]
      have hnum : |((Nat.primeCounting ⌊t⌋₊ : ℝ) - t / Real.log t) - 1| ≤
          (C₁ + C₂) * t / Real.log t ^ 2 := by
        calc |((Nat.primeCounting ⌊t⌋₊ : ℝ) - t / Real.log t) - 1|
            ≤ |(Nat.primeCounting ⌊t⌋₊ : ℝ) - t / Real.log t| + 1 := by
              simpa using abs_sub ((Nat.primeCounting ⌊t⌋₊ : ℝ) - t / Real.log t) 1
          _ ≤ C₁ * t / Real.log t ^ 2 + C₂ * t / Real.log t ^ 2 :=
              add_le_add (hpi t ht.1) (h1_le t ht.1)
          _ = (C₁ + C₂) * t / Real.log t ^ 2 := by ring
      calc |((Nat.primeCounting ⌊t⌋₊ : ℝ) - t / Real.log t) - 1| / (t * Real.log t)
          ≤ ((C₁ + C₂) * t / Real.log t ^ 2) / (t * Real.log t) :=
            div_le_div_of_nonneg_right hnum (mul_pos ht_pos hlogt_pos).le
        _ = (C₁ + C₂) * (Real.log t ^ 3)⁻¹ := by
            rw [pow_succ]; field_simp [ht_pos.ne', hlogt_pos.ne']
    have hnn_cube : 0 ≤ (C₁ + C₂) * ∫ t in (2 : ℝ)..x, (Real.log t ^ 3)⁻¹ :=
      mul_nonneg (by positivity) (TauCeti.Real.integral_inv_log_pow_nonneg 3 one_lt_two hx)
    rw [Real.norm_eq_abs, hsub]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn_cube] at hM_x
    calc |∫ t in (2 : ℝ)..x,
            (((Nat.primeCounting ⌊t⌋₊ : ℝ) - 1) / (t * Real.log t) - (Real.log t ^ 2)⁻¹)|
        ≤ ∫ t in (2 : ℝ)..x,
            |((Nat.primeCounting ⌊t⌋₊ : ℝ) - 1) / (t * Real.log t) - (Real.log t ^ 2)⁻¹| :=
          intervalIntegral.abs_integral_le_integral_abs hx
      _ ≤ ∫ t in (2 : ℝ)..x, (C₁ + C₂) * (Real.log t ^ 3)⁻¹ :=
          intervalIntegral.integral_mono_on hx (hint_pi.sub hint_inv2).abs hint_inv3 hpt
      _ = (C₁ + C₂) * ∫ t in (2 : ℝ)..x, (Real.log t ^ 3)⁻¹ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ M * ‖x / Real.log x ^ 3‖ := hM_x
  refine (hdiff_int.add integral_inv_log_sq_expansion_isBigO).congr' ?_ EventuallyEq.rfl
  filter_upwards with x
  ring

/-- Lemma 2.9:
`∑ i ∈ Finset.Icc 1 n, Real.log (Real.log p_i) = n * Real.log (Real.log p_n) -
p_n / Real.log p_n ^ 2 + O(p_n / Real.log p_n ^ 3)`. -/
theorem sum_log_log_oddPrimes_isBigO :
    (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, Real.log (Real.log (Nat.nth Nat.Prime i))) -
      ((n : ℝ) * Real.log (Real.log (Nat.nth Nat.Prime n)) -
        (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 2)) =O[Filter.atTop]
      fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3 := by
  have hcomp := (integral_primeCounting_sub_one_div_mul_log_isBigO.comp_tendsto
    tendsto_natCast_nth_prime_atTop).neg_left
  refine hcomp.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp only [Function.comp_def, Pi.neg_apply]
  rw [sum_Icc_log_log_nth_prime hn]
  ring

end Papers.arxiv_2301_11056
