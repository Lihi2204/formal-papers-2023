module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, and
   Taras Goy, "Series and sums involving the floor function", arXiv:2303.15478 (v1),
   https://arxiv.org/abs/2303.15478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Data.Nat.Fib.Basic
public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.NumberTheory.MultipleZeta.HarmonicPolylog

import Papers.arxiv_2303_15478.FloorGenerating
import PaperLib.NumberTheory.LucasLehmer.LucasNumber
import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Polylogarithmic, Harmonic, and Parity Floor Series

This module formalizes the polylogarithmic telescoping floor series, Riemann zeta floor-series
representations, harmonic-polylogarithm generating series and the resulting $\zeta(3)$ evaluation,
and the even-divisor parity generating identity with its Fibonacci and Lucas specializations from
Section 2 of Adegoke, Frontczak, and Goy (`arXiv:2303.15478v1`, lines 463–552).

## Main declarations

* `hasSum_div_mul_pow_div_zpow_sub`, `tsum_div_mul_pow_div_zpow_sub`,
  `hasSum_neg_one_pow_mul_div_mul_pow_div_zpow_add`,
  `tsum_neg_one_pow_mul_div_mul_pow_div_zpow_add`,
  `not_summable_div_one_mul_pow_div_zpow_sub_one`: complex polylogarithm telescoping floor series
  (`HasSum` and `tsum` forms) for all `1 ≤ k`, `m ∈ ℤ`, and `‖z‖ < 1`, plus the boundary divergence
  counterexample at `k = 1`, `m = 1`, `z = 1`.
* `hasSum_div_mul_pow_div_pow_sub`, `tsum_div_mul_pow_div_pow_sub`,
  `hasSum_neg_one_pow_mul_div_mul_pow_div_pow_add`,
  `tsum_neg_one_pow_mul_div_mul_pow_div_pow_add`,
  `tendsto_sum_range_div_mul_pow_div_pow_sub`,
  `tendsto_sum_range_neg_one_pow_mul_div_mul_pow_div_pow_add`,
  `hasSum_div_mul_pow_div_pow_sub_of_mem_Icc_zero_one`,
  `tsum_div_mul_pow_div_pow_sub_of_mem_Icc_zero_one`,
  `hasSum_div_mul_pow_div_pow_sub_of_three_le`,
  `hasSum_neg_one_pow_mul_div_mul_pow_div_pow_add_of_three_le`,
  `not_summable_div_one_mul_pow_div_pow_sub_one`,
  `tendsto_sum_range_div_one_mul_pow_div_pow_sub_one_atTop`: real polylogarithm telescoping floor
  series on `(-1, 1)` for `m ∈ ℕ`, on `[-1, 1]` for `2 ≤ m` (partial-sum convergence, unconditional
  `HasSum` on `[0, 1]`, and absolute `HasSum` for `3 ≤ m`), and divergence at
  `(k, m, x) = (1, 1, 1)`.
* `hasSum_div_mul_pow_sub_div_pow_mul_polylog_one`, `polylog_one_eq_pow_mul_tsum_div`,
  `hasSum_div_mul_pow_sub_div_pow_mul_riemannZeta`, `riemannZeta_eq_pow_mul_tsum_div`: real and
  complex Riemann zeta floor-series representations (`1 ≤ k`, `2 ≤ m`).
* `hasSum_harmonic_div_mul_pow_div_succ_sq`, `tsum_harmonic_div_mul_pow_div_succ_sq`,
  `tsum_harmonic_div_mul_pow_div_succ_sq_re_riemannZeta`,
  `hasSum_harmonic_div_two_div_sqrt_two_pow`,
  `polylog_three_one_eq_harmonic_floor_series`,
  `riemannZeta_three_eq_harmonic_floor_series`: harmonic-polylogarithm generating floor series
  (`1 ≤ k`, `z ∈ (0, 1)`) and the exact $\zeta(3)$ series representation at `z = 1 / √2`.
* `hasSum_one_sub_mul_div_mul_pow`, `hasSum_one_add_mul_neg_one_pow_mul_div_mul_pow`,
  `hasSum_one_sub_sub_one_add_mul_neg_one_pow_div_mul_pow`, `one_sub_mul_tsum_div_mul_pow_eq`:
  even-divisor parity generating identity over `[RCLike 𝕜]`.
* `sum_range_two_mul_neg_one_pow_mul_div`, `sum_range_two_mul_add_one_neg_one_pow_mul_div`,
  `tendsto_sum_range_neg_one_pow_mul_div_zero_iff`,
  `not_tendsto_sum_range_neg_one_pow_const_one_div_two`: alternating floor partial sums for even
  divisors, sharp `a_n → 0` equivalence, and counterexample at `a_n ≡ 1`, `k = 2`.
* `hasSum_one_sub_three_neg_one_pow_div_two_pow_fib`,
  `hasSum_one_sub_three_neg_one_pow_div_two_pow_fib_succ`,
  `tsum_one_sub_three_neg_one_pow_div_two_pow_fib_succ`,
  `hasSum_one_sub_three_neg_one_pow_div_two_pow_lucas`,
  `hasSum_one_sub_three_neg_one_pow_div_two_pow_lucas_succ`,
  `tsum_one_sub_three_neg_one_pow_div_two_pow_lucas_succ_ne_zero`,
  `hasSum_one_sub_two_neg_one_pow_div_three_pow_mul_fib`,
  `hasSum_one_sub_two_neg_one_pow_div_three_pow_mul_fib_succ`,
  `tsum_one_sub_two_neg_one_pow_div_three_pow_mul_fib_succ`,
  `hasSum_one_sub_two_neg_one_pow_div_three_pow_mul_lucas`,
  `hasSum_one_sub_two_neg_one_pow_div_three_pow_mul_lucas_succ`,
  `tsum_one_sub_two_neg_one_pow_div_three_pow_mul_lucas_succ`,
  `hasSum_three_sub_five_neg_one_pow_div_four_pow_fib`,
  `hasSum_three_sub_five_neg_one_pow_div_four_pow_fib_succ`,
  `tsum_three_sub_five_neg_one_pow_div_four_pow_fib_succ`,
  `hasSum_three_sub_five_neg_one_pow_div_four_pow_lucas`,
  `hasSum_three_sub_five_neg_one_pow_div_four_pow_lucas_succ`,
  `tsum_three_sub_five_neg_one_pow_div_four_pow_lucas_succ_ne_zero`: Fibonacci and Lucas parity
  floor series from Example 4, including the exact `4` evaluation and `≠ 0` counterexamples for
  `n ≥ 1` Lucas series.

## Source correspondence

* `main.tex` (`arXiv:2303.15478v1`):
  * Section 2, Lemma 6 (Equation (17)) and Remark 4 (lines 464–500).
  * Section 2, Lemma 7 (Equation (18)) and Remark 5 (lines 501–527).
  * Section 2, Lemma 8 (Equation (19)) and Example 4 (lines 528–552).

## Formalization Notes

* Section 2, Lemma 6 (Equation (17), `main.tex` lines 464–469): the statement claims
  convergence for all `m ∈ ℤ` and `|z| ≤ 1`, and Remark 4 (`main.tex` line 496) evaluates at
  `z = e^{2πi} = 1` for `m`. For `m ≤ 1` at `z = 1` (e.g., `k = 1`, `m = 1`, `z = 1`), the series
  collapses to the shifted harmonic series `∑_{n = 0}^∞ 1 / (n + 2)` and diverges
  (`not_summable_div_one_mul_pow_div_zpow_sub_one`, `not_summable_div_one_mul_pow_div_pow_sub_one`,
  `tendsto_sum_range_div_one_mul_pow_div_pow_sub_one_atTop`). On `‖z‖ < 1` it holds for all
  `m ∈ ℤ`, and on `x ∈ [-1, 1]` partial sums converge for `m ≥ 2` (unconditionally for `x ∈ [0, 1]`
  or `m ≥ 3`).
* Section 2, Lemma 7 (Equation (18), `main.tex` lines 501–509): printed for `|z| < 1`, the
  right-hand side contains `log z` (singular at `z = 0` and branch-dependent off `(0, ∞)`) and
  `Li_2(1 - z^k)`, `Li_3(1 - z^k)` whose power-series definition (`main.tex` line 470) requires
  `|1 - z^k| < 1`. Restricting to real `z ∈ (0, 1)` ensures `z > 0` and `1 - z^k ∈ (0, 1)`, so all
  logarithms and polylogarithms are real-valued and convergent, and covers Remark 5 at `z = 1 / √2`
  (`hasSum_harmonic_div_mul_pow_div_succ_sq`, `tsum_harmonic_div_mul_pow_div_succ_sq`).
* Section 2, Lemma 8 (`main.tex` lines 534–537): the statement asserts that
  `∑_{n = 0}^∞ (-1)^n a_{⌊n / k⌋} = 0` for all convergent sequences `(a_n)` and positive even `k`.
  The partial sums actually vanish at even cutoffs `2 M` and equal `a_{⌊(2 M) / k⌋}` at odd
  cutoffs `2 M + 1`, so the series converges to `0` if and only if `a_n → 0`
  (`tendsto_sum_range_neg_one_pow_mul_div_zero_iff`). For `a_n ≡ 1` and `k = 2`, `(a_n)` converges
  to `1` while the partial sums oscillate between `0` and `1`
  (`not_tendsto_sum_range_neg_one_pow_const_one_div_two`).
* Section 2, Example 4 (`main.tex` lines 545–550): both `n ≥ 1` Lucas identities omit the `n = 0`
  term because `L_0 = 2 ≠ 0 = F_0`. Starting at `n = 0` gives `0`
  (`hasSum_one_sub_three_neg_one_pow_div_two_pow_lucas`,
  `hasSum_three_sub_five_neg_one_pow_div_four_pow_lucas`), whereas starting at `n = 1` gives `4 ≠ 0`
  (`hasSum_one_sub_three_neg_one_pow_div_two_pow_lucas_succ`,
  `tsum_one_sub_three_neg_one_pow_div_two_pow_lucas_succ_ne_zero`,
  `hasSum_three_sub_five_neg_one_pow_div_four_pow_lucas_succ`,
  `tsum_three_sub_five_neg_one_pow_div_four_pow_lucas_succ_ne_zero`).
-/

public section

open PaperLib
open scoped goldenRatio Topology

namespace Papers.arxiv_2303_15478

/-! ### Algebraic partial-sum telescoping for polylogarithm floor series -/

private theorem sum_range_div_mul_pow_div_zpow_sub {F : Type*} [Field F] [CharZero F] {k : ℕ}
    (hk : 1 ≤ k) (m : ℤ) (z : F) (N : ℕ) :
    ∑ n ∈ Finset.range N, (((n + 1) / k : ℕ) : F) *
        (z ^ (n + 1) / ((n + 1 : ℕ) : F) ^ m - z ^ (n + 2) / ((n + 2 : ℕ) : F) ^ m) =
      (1 / (k : F) ^ m) *
        (∑ q ∈ Finset.range (N / k), (z ^ k) ^ (q + 1) / ((q + 1 : ℕ) : F) ^ m) -
        ((N / k : ℕ) : F) * z ^ (N + 1) / ((N + 1 : ℕ) : F) ^ m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hdiv : k ∣ N + 1
    · obtain ⟨q, hq⟩ := hdiv
      have hq_pos : 1 ≤ q := by
        rcases q with _ | q'
        · simp at hq
        · omega
      have hN_div : N / k = q - 1 := by
        have hmul_sub := Nat.mul_sub_left_distrib k q 1
        rw [show N = k * (q - 1) + (N - k * (q - 1)) by omega, Nat.mul_add_div hk,
          Nat.div_eq_of_lt (by omega), add_zero]
      have hN1_div : (N + 1) / k = q := by rw [hq, Nat.mul_div_cancel_left q hk]
      have hq_succ : q = (q - 1) + 1 := by omega
      rw [hN_div, hN1_div]
      conv_rhs => rw [hq_succ, Finset.sum_range_succ, ← hq_succ]
      have hq_cast : ((q - 1 : ℕ) : F) = (q : F) - 1 := by
        rw [Nat.cast_sub hq_pos, Nat.cast_one]
      have hN1_cast : ((N + 1 : ℕ) : F) = (k : F) * (q : F) := by exact_mod_cast hq
      have hzk_pow : (z ^ k) ^ q = z ^ (N + 1) := by rw [← pow_mul, ← hq]
      have hzpow_mul : ((k : F) * (q : F)) ^ m = (k : F) ^ m * (q : F) ^ m :=
        mul_zpow (k : F) (q : F) m
      rw [hq_cast, hN1_cast, hzpow_mul, hzk_pow, show N + 1 + 1 = N + 2 from rfl]
      have hk_ne : (k : F) ^ m ≠ 0 := zpow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))
      have hq_ne : (q : F) ^ m ≠ 0 := zpow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))
      field_simp
      ring
    · have hN_div : (N + 1) / k = N / k := by
        have hrem_pos : 0 < (N + 1) % k :=
          Nat.pos_of_ne_zero fun h0 ↦ hdiv (Nat.dvd_of_mod_eq_zero h0)
        have hmod : N + 1 = k * ((N + 1) / k) + (N + 1) % k := (Nat.div_add_mod (N + 1) k).symm
        have hN_eq : N = k * ((N + 1) / k) + ((N + 1) % k - 1) := by omega
        have hlt : (N + 1) % k - 1 < k := by
          have := Nat.mod_lt (N + 1) hk
          omega
        conv_rhs => rw [hN_eq, Nat.mul_add_div hk, Nat.div_eq_of_lt hlt, add_zero]
      rw [hN_div, show N + 1 + 1 = N + 2 from rfl]
      ring

private theorem tendsto_nat_div_atTop {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun N : ℕ ↦ N / k) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  exact ⟨k * b, fun n hn ↦ (Nat.le_div_iff_mul_le hk).mpr (by simpa [mul_comm] using hn)⟩

/-! ### Complex polylogarithm telescoping floor series -/

private theorem hasSum_pow_mul_polylog_neg_nat (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) ^ r * z ^ (n + 1))
      (TauCeti.Polylog.polylog (-(r : ℤ)) z) := by
  induction r generalizing z with
  | zero =>
    rw [Nat.cast_zero, neg_zero, TauCeti.Polylog.polylog_zero_weight]
    simpa [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hz).mul_left z
  | succ r ih =>
    set ρ : ℝ := (‖z‖ + 1) / 2
    have hρ0 : 0 < ρ := by positivity
    have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
    have hzρ : ‖z‖ < ρ := by dsimp [ρ]; linarith
    have hρ_ne : ρ ≠ 0 := hρ0.ne'
    have hu : Summable (fun n : ℕ ↦ ρ⁻¹ * (((n + 1 : ℕ) : ℝ) ^ (r + 1) * ρ ^ (n + 1))) := by
      have hb : Summable (fun n : ℕ ↦ (n : ℝ) ^ (r + 1) * ρ ^ n) :=
        summable_pow_mul_geometric_of_norm_lt_one (r + 1)
          (by rwa [Real.norm_eq_abs, abs_of_pos hρ0])
      exact ((hb.comp_injective Nat.succ_injective).mul_left ρ⁻¹).congr fun _ ↦ rfl
    have hderiv_tsum :
        HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ r * w ^ (n + 1))
          (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (r + 1) * z ^ n) z := by
      refine hasDerivAt_tsum_of_isPreconnected
        (g := fun n w ↦ ((n + 1 : ℕ) : ℂ) ^ r * w ^ (n + 1))
        (g' := fun n w ↦ ((n + 1 : ℕ) : ℂ) ^ (r + 1) * w ^ n)
        (u := fun n : ℕ ↦ ρ⁻¹ * (((n + 1 : ℕ) : ℝ) ^ (r + 1) * ρ ^ (n + 1)))
        (t := Metric.ball (0 : ℂ) ρ) (y₀ := (0 : ℂ))
        hu Metric.isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected
        (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) (Metric.mem_ball_self hρ0) ?_
        (by simpa using hzρ)
      · refine ((hasDerivAt_pow (n + 1) y).const_mul (((n + 1 : ℕ) : ℂ) ^ r)).congr_deriv ?_
        rw [Nat.add_sub_cancel, pow_succ (((n + 1 : ℕ) : ℂ)) r]; ring
      · have hyρ : ‖y‖ ≤ ρ := (by simpa using hy : ‖y‖ < ρ).le
        rw [norm_mul, norm_pow, Complex.norm_natCast, norm_pow]
        calc
          ((n + 1 : ℕ) : ℝ) ^ (r + 1) * ‖y‖ ^ n
            ≤ ((n + 1 : ℕ) : ℝ) ^ (r + 1) * ρ ^ n :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hyρ n) (by positivity)
          _ = ρ⁻¹ * (((n + 1 : ℕ) : ℝ) ^ (r + 1) * ρ ^ (n + 1)) := by
              rw [pow_succ ρ n]; field_simp
      · simp only [pow_succ, mul_zero]
        exact summable_zero
    have heq_ev : (fun w : ℂ ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ r * w ^ (n + 1)) =ᶠ[𝓝 z]
        TauCeti.Polylog.polylog (-(r : ℤ)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (show z ∈ Metric.ball (0 : ℂ) 1 by simpa using hz)] with w hw
      exact (ih (by simpa using hw)).tsum_eq
    have hderiv_poly := (hderiv_tsum.congr_of_eventuallyEq heq_ev.symm).deriv
    have hsumm_n : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) ^ (r + 1) * z ^ n) := by
      refine Summable.of_norm_bounded
        (g := fun n : ℕ ↦ ρ⁻¹ * (((n + 1 : ℕ) : ℝ) ^ (r + 1) * ρ ^ (n + 1))) hu fun n ↦ ?_
      rw [norm_mul, norm_pow, Complex.norm_natCast, norm_pow]
      calc
        ((n + 1 : ℕ) : ℝ) ^ (r + 1) * ‖z‖ ^ n
          ≤ ((n + 1 : ℕ) : ℝ) ^ (r + 1) * ρ ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzρ.le n) (by positivity)
        _ = ρ⁻¹ * (((n + 1 : ℕ) : ℝ) ^ (r + 1) * ρ ^ (n + 1)) := by
            rw [pow_succ ρ n]; field_simp
    rw [TauCeti.Polylog.polylog_neg_nat_succ, hderiv_poly]
    exact (hsumm_n.hasSum.mul_left z).congr_fun fun n ↦ by rw [pow_succ']; ring

private theorem hasSum_polylog_int (m : ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ m)
      (TauCeti.Polylog.polylog m z) := by
  rcases m with a | r
  · have hsumm : Summable (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ a) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖z‖ ^ (n + 1))
        ((summable_geometric_of_lt_one (norm_nonneg z) hz).comp_injective Nat.succ_injective)
        fun n ↦ ?_
      rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]
      exact div_le_self (pow_nonneg (norm_nonneg z) _)
        (one_le_pow₀ (by exact_mod_cast Nat.succ_pos n))
    have htsum : (∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ a) =
        TauCeti.Polylog.polylog (a : ℤ) z := by
      rw [← MultipleZeta.multiplePolylog_singleton_eq_tauCeti hz,
        MultipleZeta.multiplePolylog_singleton]
      exact tsum_congr fun n ↦ by push_cast; rfl
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, ← htsum] using hsumm.hasSum
  · have h := hasSum_pow_mul_polylog_neg_nat (r + 1) hz
    have hm : Int.negSucc r = -((r + 1 : ℕ) : ℤ) := rfl
    rw [hm]
    refine h.congr_fun fun n ↦ ?_
    rw [zpow_neg, zpow_natCast, div_inv_eq_mul, mul_comm]

private theorem norm_zpow_bound (m : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    ‖((N : ℂ) ^ m)⁻¹‖ ≤ (N : ℝ) ^ m.natAbs := by
  rw [norm_inv, norm_zpow, Complex.norm_natCast]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm
    rw [zpow_natCast, Int.natAbs_natCast]
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ hN1)).trans (one_le_pow₀ hN1)
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = -((r + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
    rw [zpow_neg, inv_inv, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]

/-- Complex polylogarithm telescoping floor series on the open unit disk `‖z‖ < 1` for every
`1 ≤ k` and every integer weight `m ∈ ℤ` (`HasSum` form). -/
theorem hasSum_div_mul_pow_div_zpow_sub {k : ℕ} (hk : 1 ≤ k) (m : ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (((n + 1) / k : ℕ) : ℂ) *
        (z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ m - z ^ (n + 2) / ((n + 2 : ℕ) : ℂ) ^ m))
      ((1 / (k : ℂ) ^ m) * TauCeti.Polylog.polylog m (z ^ k)) := by
  have hzk : ‖z ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
  have hpoly := ((hasSum_polylog_int m hzk).mul_left (1 / (k : ℂ) ^ m)).tendsto_sum_nat.comp
    (tendsto_nat_div_atTop hk)
  have hmaj : Summable (fun n : ℕ ↦ 2 * (((n + 2 : ℕ) : ℝ) ^ (m.natAbs + 1) * ‖z‖ ^ (n + 1))) := by
    by_cases hz0 : z = 0
    · subst hz0; simp only [norm_zero, zero_pow (Nat.succ_ne_zero _), mul_zero]; exact summable_zero
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hbase : Summable (fun j : ℕ ↦ (j : ℝ) ^ (m.natAbs + 1) * ‖z‖ ^ j) :=
        summable_pow_mul_geometric_of_norm_lt_one (m.natAbs + 1)
          (by simpa [Real.norm_eq_abs, abs_of_pos hz_pos] using hz)
      have hcomp := (hbase.comp_injective (add_left_injective 2)).mul_left (2 * ‖z‖⁻¹)
      refine hcomp.congr fun n ↦ ?_
      dsimp [Function.comp_def]
      rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ ‖z‖ (n + 1)]
      field_simp [hz_pos.ne']
  have hsumm : Summable (fun n : ℕ ↦ (((n + 1) / k : ℕ) : ℂ) *
      (z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ m - z ^ (n + 2) / ((n + 2 : ℕ) : ℂ) ^ m)) := by
    refine Summable.of_norm_bounded hmaj fun n ↦ ?_
    have hdiv_le : (((n + 1) / k : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_le_self (n + 1) k).trans (Nat.le_succ (n + 1))
    have hb1 : ‖z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ m‖ ≤
        ((n + 2 : ℕ) : ℝ) ^ m.natAbs * ‖z‖ ^ (n + 1) := by
      rw [div_eq_mul_inv, norm_mul, norm_pow, mul_comm]
      have hb := norm_zpow_bound m (Nat.succ_pos n)
      have hle : ((n + 1 : ℕ) : ℝ) ^ m.natAbs ≤ ((n + 2 : ℕ) : ℝ) ^ m.natAbs :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ (n + 1)) _
      exact mul_le_mul_of_nonneg_right (hb.trans hle) (pow_nonneg (norm_nonneg z) _)
    have hb2 : ‖z ^ (n + 2) / ((n + 2 : ℕ) : ℂ) ^ m‖ ≤
        ((n + 2 : ℕ) : ℝ) ^ m.natAbs * ‖z‖ ^ (n + 1) := by
      rw [div_eq_mul_inv, norm_mul, norm_pow, mul_comm]
      have hb := norm_zpow_bound m (show 1 ≤ n + 2 by omega)
      have hz_le : ‖z‖ ^ (n + 2) ≤ ‖z‖ ^ (n + 1) := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) _) hz.le
      exact mul_le_mul hb hz_le (by positivity) (by positivity)
    rw [norm_mul, Complex.norm_natCast]
    calc
      (((n + 1) / k : ℕ) : ℝ) *
          ‖z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ m - z ^ (n + 2) / ((n + 2 : ℕ) : ℂ) ^ m‖
        ≤ ((n + 2 : ℕ) : ℝ) *
            (‖z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ m‖ +
              ‖z ^ (n + 2) / ((n + 2 : ℕ) : ℂ) ^ m‖) :=
          mul_le_mul hdiv_le (norm_sub_le _ _) (norm_nonneg _) (by positivity)
      _ ≤ ((n + 2 : ℕ) : ℝ) *
            (((n + 2 : ℕ) : ℝ) ^ m.natAbs * ‖z‖ ^ (n + 1) +
              ((n + 2 : ℕ) : ℝ) ^ m.natAbs * ‖z‖ ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (by positivity)
      _ = 2 * (((n + 2 : ℕ) : ℝ) ^ (m.natAbs + 1) * ‖z‖ ^ (n + 1)) := by
          rw [pow_succ' (((n + 2 : ℕ) : ℝ)) m.natAbs]; ring
  have htail : Filter.Tendsto
      (fun N : ℕ ↦ ((N / k : ℕ) : ℂ) * z ^ (N + 1) / ((N + 1 : ℕ) : ℂ) ^ m)
      Filter.atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hmaj.tendsto_atTop_zero
    have hdiv_le : ((N / k : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_le_self N k).trans (by omega : N ≤ N + 2)
    have hb := norm_zpow_bound m (Nat.succ_pos N)
    have hle : ((N + 1 : ℕ) : ℝ) ^ m.natAbs ≤ ((N + 2 : ℕ) : ℝ) ^ m.natAbs :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ (N + 1)) _
    rw [div_eq_mul_inv, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    calc
      ((N / k : ℕ) : ℝ) * ‖z‖ ^ (N + 1) * ‖(((N + 1 : ℕ) : ℂ) ^ m)⁻¹‖
        ≤ ((N + 2 : ℕ) : ℝ) * ‖z‖ ^ (N + 1) * ((N + 2 : ℕ) : ℝ) ^ m.natAbs :=
          mul_le_mul (mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg (norm_nonneg z) _))
            (hb.trans hle) (norm_nonneg _) (by positivity)
      _ ≤ 2 * (((N + 2 : ℕ) : ℝ) ^ (m.natAbs + 1) * ‖z‖ ^ (N + 1)) := by
          rw [pow_succ' (((N + 2 : ℕ) : ℝ)) m.natAbs]
          have : 0 ≤ ((N + 2 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) ^ m.natAbs * ‖z‖ ^ (N + 1) := by
            positivity
          linarith
  have hlim := hpoly.sub htail
  rw [sub_zero] at hlim
  refine hsumm.hasSum_iff_tendsto_nat.mpr (hlim.congr fun N ↦ ?_)
  rw [Function.comp_apply, ← Finset.mul_sum, ← sum_range_div_mul_pow_div_zpow_sub hk m z N]

/-- Complex polylogarithm telescoping floor series (`tsum` form) for `1 ≤ k`, `m ∈ ℤ`, and
`‖z‖ < 1`. -/
theorem tsum_div_mul_pow_div_zpow_sub {k : ℕ} (hk : 1 ≤ k) (m : ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' n : ℕ, (((n + 1) / k : ℕ) : ℂ) *
        (z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ m - z ^ (n + 2) / ((n + 2 : ℕ) : ℂ) ^ m) =
      (1 / (k : ℂ) ^ m) * TauCeti.Polylog.polylog m (z ^ k) :=
  (hasSum_div_mul_pow_div_zpow_sub hk m hz).tsum_eq

/-- Alternating complex polylogarithm telescoping floor series on the open unit disk `‖z‖ < 1` for
`1 ≤ k` and `m ∈ ℤ` (`HasSum` form). -/
theorem hasSum_neg_one_pow_mul_div_mul_pow_div_zpow_add {k : ℕ} (hk : 1 ≤ k) (m : ℤ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (((n + 1) / k : ℕ) : ℂ) *
        (z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ m + z ^ (n + 2) / ((n + 2 : ℕ) : ℂ) ^ m))
      (-(1 / (k : ℂ) ^ m) * TauCeti.Polylog.polylog m ((-1 : ℂ) ^ k * z ^ k)) := by
  have h := (hasSum_div_mul_pow_div_zpow_sub hk m (z := -z) (by simpa using hz)).neg
  have hpow : (-z) ^ k = (-1 : ℂ) ^ k * z ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
  rw [hpow, ← neg_mul] at h
  exact h.congr_fun fun n ↦ by
    rw [neg_eq_neg_one_mul z, mul_pow, mul_pow, pow_succ (-1 : ℂ) n, pow_succ (-1 : ℂ) (n + 1)]
    ring

/-- Alternating complex polylogarithm telescoping floor series (`tsum` form) for `1 ≤ k`, `m ∈ ℤ`,
and `‖z‖ < 1`. -/
theorem tsum_neg_one_pow_mul_div_mul_pow_div_zpow_add {k : ℕ} (hk : 1 ≤ k) (m : ℤ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    ∑' n : ℕ, (-1 : ℂ) ^ n * (((n + 1) / k : ℕ) : ℂ) *
        (z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ m + z ^ (n + 2) / ((n + 2 : ℕ) : ℂ) ^ m) =
      -(1 / (k : ℂ) ^ m) * TauCeti.Polylog.polylog m ((-1 : ℂ) ^ k * z ^ k) :=
  (hasSum_neg_one_pow_mul_div_mul_pow_div_zpow_add hk m hz).tsum_eq

/-- Boundary counterexample at `k = 1`, `m = 1`, and `z = 1` (`‖(1 : ℂ)‖ ≤ 1`): the polylogarithm
telescoping floor series reduces to the shifted harmonic series `∑_{n = 0}^∞ 1 / (n + 2)` and fails
to be summable. -/
theorem not_summable_div_one_mul_pow_div_zpow_sub_one :
    ¬ Summable (fun n : ℕ ↦ (((n + 1) / 1 : ℕ) : ℂ) *
        ((1 : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ (1 : ℤ) -
          (1 : ℂ) ^ (n + 2) / ((n + 2 : ℕ) : ℂ) ^ (1 : ℤ))) := by
  intro h
  have hcongr : (fun n : ℕ ↦ (((n + 1) / 1 : ℕ) : ℂ) *
      ((1 : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ (1 : ℤ) -
        (1 : ℂ) ^ (n + 2) / ((n + 2 : ℕ) : ℂ) ^ (1 : ℤ))) =
      fun n : ℕ ↦ ((1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
    ext n
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.div_one, one_pow, one_pow, zpow_one, zpow_one, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_natCast]
    have hcast : ((n + 2 : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
    field_simp
    rw [hcast]
    ring
  rw [hcongr] at h
  exact Real.not_summable_one_div_natCast
    ((_root_.summable_nat_add_iff 2).mp (Complex.summable_ofReal.mp h))

/-! ### Even-divisor parity generating identity -/

/-- For `1 ≤ k` and `‖z‖ < 1` over `[RCLike 𝕜]`, multiplying `(a (n / k) * z ^ n)` by `1 - z` sums
to `(1 - z ^ k) * S` whenever `HasSum (fun n ↦ a n * (z ^ k) ^ n) S`. -/
theorem hasSum_one_sub_mul_div_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) {z S : 𝕜}
    (hz : ‖z‖ < 1) {a : ℕ → 𝕜} (hS : HasSum (fun n : ℕ ↦ a n * (z ^ k) ^ n) S) :
    HasSum (fun n : ℕ ↦ (1 - z) * (a (n / k) * z ^ n)) ((1 - z ^ k) * S) := by
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hz
  have h := (hasSum_div_mul_pow hk hz hS).mul_left (1 - z)
  have hrhs : (1 - z) * ((1 - z ^ k) / (1 - z) * S) = (1 - z ^ k) * S := by field_simp
  rwa [hrhs] at h

/-- For a positive even integer `k` and `‖z‖ < 1` over `[RCLike 𝕜]`, multiplying
`(-1)^n * a (n / k) * z ^ n` by `1 + z` sums to `(1 - z ^ k) * S` whenever
`HasSum (fun n ↦ a n * (z ^ k) ^ n) S`. -/
theorem hasSum_one_add_mul_neg_one_pow_mul_div_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk_even : Even k) {z S : 𝕜} (hz : ‖z‖ < 1) {a : ℕ → 𝕜}
    (hS : HasSum (fun n : ℕ ↦ a n * (z ^ k) ^ n) S) :
    HasSum (fun n : ℕ ↦ (1 + z) * ((-1 : 𝕜) ^ n * a (n / k) * z ^ n)) ((1 - z ^ k) * S) := by
  have hzp1 : 1 + z ≠ 0 := fun h0 ↦ by
    have hzn : z = -1 := eq_neg_of_add_eq_zero_right h0
    simp [hzn] at hz
  have hk1 : (-1 : 𝕜) ^ k = 1 := hk_even.neg_one_pow
  have hS' : HasSum (fun n : ℕ ↦ a n * ((-1 : 𝕜) ^ k * z ^ k) ^ n) S := by
    simpa only [hk1, one_mul] using hS
  have h := (hasSum_div_mul_neg_one_pow_mul_pow hk_pos hz hS').mul_left (1 + z)
  have hrhs : (1 + z) * ((1 + (-1 : 𝕜) ^ (k + 1) * z ^ k) / (1 + z) * S) = (1 - z ^ k) * S := by
    rw [pow_succ, hk1]
    field_simp
    ring
  rw [hrhs] at h
  exact h.congr_fun fun n ↦ by ring

/-- Combined `HasSum` form of the even-divisor parity generating identity: for positive
even `k`, `‖z‖ < 1`, and `Summable (fun n ↦ a n * (z ^ k) ^ n)`, the series
`((1 - z) - (1 + z) * (-1)^n) * a (n / k) * z ^ n` has sum `0`. -/
theorem hasSum_one_sub_sub_one_add_mul_neg_one_pow_div_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk_even : Even k) {z : 𝕜} (hz : ‖z‖ < 1) {a : ℕ → 𝕜}
    (ha : Summable (fun n : ℕ ↦ a n * (z ^ k) ^ n)) :
    HasSum (fun n : ℕ ↦ ((1 - z) - (1 + z) * (-1 : 𝕜) ^ n) * a (n / k) * z ^ n) 0 := by
  have h1 := hasSum_one_sub_mul_div_mul_pow hk_pos hz ha.hasSum
  have h2 := hasSum_one_add_mul_neg_one_pow_mul_div_mul_pow hk_pos hk_even hz ha.hasSum
  simpa only [sub_self] using (h1.sub h2).congr_fun fun n ↦ by ring

/-- Infinite-sum parity identity `(1 - z) ∑' n, a (n / k) z^n = (1 + z) ∑' n, (-1)^n a (n / k) z^n`
for a positive even integer `k` and `‖z‖ < 1` over `[RCLike 𝕜]`. -/
theorem one_sub_mul_tsum_div_mul_pow_eq {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk_pos : 1 ≤ k)
    (hk_even : Even k) {z : 𝕜} (hz : ‖z‖ < 1) (a : ℕ → 𝕜) :
    (1 - z) * ∑' n : ℕ, a (n / k) * z ^ n =
      (1 + z) * ∑' n : ℕ, (-1 : 𝕜) ^ n * a (n / k) * z ^ n := by
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hz
  have hzp1 : 1 + z ≠ 0 := fun h0 ↦ by
    have hzn : z = -1 := eq_neg_of_add_eq_zero_right h0
    simp [hzn] at hz
  have hk1 : (-1 : 𝕜) ^ k = 1 := hk_even.neg_one_pow
  have hcomm : (∑' n : ℕ, (-1 : 𝕜) ^ n * a (n / k) * z ^ n) =
      ∑' n : ℕ, a (n / k) * (-1 : 𝕜) ^ n * z ^ n :=
    tsum_congr fun n ↦ by ring
  rw [tsum_div_mul_pow hk_pos hz a, hcomm, tsum_div_mul_neg_one_pow_mul_pow hk_pos hz a,
    pow_succ, hk1, one_mul]
  field_simp
  ring

/-! ### Real polylogarithm telescoping floor series and Riemann zeta representations -/

private theorem sum_range_div_mul_pow_div_pow_sub_real {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (x : ℝ)
    (N : ℕ) :
    ∑ n ∈ Finset.range N, (((n + 1) / k : ℕ) : ℝ) *
        (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ m - x ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ^ m) =
      (1 / (k : ℝ) ^ m) *
        (∑ q ∈ Finset.range (N / k), (x ^ k) ^ (q + 1) / ((q + 1 : ℕ) : ℝ) ^ m) -
        ((N / k : ℕ) : ℝ) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ) ^ m := by
  simpa only [zpow_natCast] using sum_range_div_mul_pow_div_zpow_sub hk (m : ℤ) x N

/-- Real polylogarithm telescoping floor series on the open unit interval `|x| < 1` for `1 ≤ k`
and every `m ∈ ℕ` (`HasSum` form). -/
theorem hasSum_div_mul_pow_div_pow_sub {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (((n + 1) / k : ℕ) : ℝ) *
        (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ m - x ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ^ m))
      ((1 / (k : ℝ) ^ m) * MultipleZeta.polylog m (x ^ k)) := by
  have hcx : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hx
  have hxk : |x ^ k| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by omega)
  have hc := Complex.reCLM.hasSum (hasSum_div_mul_pow_div_zpow_sub hk (m : ℤ) hcx)
  have hrhs : (1 / (k : ℂ) ^ (m : ℤ)) * TauCeti.Polylog.polylog (m : ℤ) ((x : ℂ) ^ k) =
      (((1 / (k : ℝ) ^ m) * MultipleZeta.polylog m (x ^ k) : ℝ) : ℂ) := by
    rw [zpow_natCast, ← Complex.ofReal_pow x k,
      ← MultipleZeta.ofReal_polylog_eq_tauCeti_polylog m hxk]
    push_cast
    rfl
  rw [hrhs, Complex.reCLM_apply, Complex.ofReal_re] at hc
  refine hc.congr_fun fun n ↦ ?_
  simp only [Complex.reCLM_apply, zpow_natCast]
  norm_cast

/-- Real polylogarithm telescoping floor series (`tsum` form) for `1 ≤ k`, `m ∈ ℕ`, and
`|x| < 1`. -/
theorem tsum_div_mul_pow_div_pow_sub {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {x : ℝ} (hx : |x| < 1) :
    ∑' n : ℕ, (((n + 1) / k : ℕ) : ℝ) *
        (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ m - x ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ^ m) =
      (1 / (k : ℝ) ^ m) * MultipleZeta.polylog m (x ^ k) :=
  (hasSum_div_mul_pow_div_pow_sub hk m hx).tsum_eq

/-- Alternating real polylogarithm telescoping floor series on `|x| < 1` for `1 ≤ k` and `m ∈ ℕ`
(`HasSum` form). -/
theorem hasSum_neg_one_pow_mul_div_mul_pow_div_pow_add {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {x : ℝ}
    (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (((n + 1) / k : ℕ) : ℝ) *
        (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ m + x ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ^ m))
      (-(1 / (k : ℝ) ^ m) * MultipleZeta.polylog m ((-1 : ℝ) ^ k * x ^ k)) := by
  have h := (hasSum_div_mul_pow_div_pow_sub hk m (x := -x) (by simpa using hx)).neg
  have hpow : (-x) ^ k = (-1 : ℝ) ^ k * x ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
  rw [hpow, ← neg_mul] at h
  exact h.congr_fun fun n ↦ by
    rw [neg_eq_neg_one_mul x, mul_pow, mul_pow, pow_succ (-1 : ℝ) n, pow_succ (-1 : ℝ) (n + 1)]
    ring

/-- Alternating real polylogarithm telescoping floor series (`tsum` form) for `1 ≤ k`, `m ∈ ℕ`,
and `|x| < 1`. -/
theorem tsum_neg_one_pow_mul_div_mul_pow_div_pow_add {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {x : ℝ}
    (hx : |x| < 1) :
    ∑' n : ℕ, (-1 : ℝ) ^ n * (((n + 1) / k : ℕ) : ℝ) *
        (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ m + x ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ^ m) =
      -(1 / (k : ℝ) ^ m) * MultipleZeta.polylog m ((-1 : ℝ) ^ k * x ^ k) :=
  (hasSum_neg_one_pow_mul_div_mul_pow_div_pow_add hk m hx).tsum_eq

/-- On the full closed interval `x ∈ [-1, 1]` and for every integer weight `2 ≤ m`, the partial
sums of the polylogarithm telescoping floor series converge to `(1 / k^m) Li_m(x^k)`. -/
theorem tendsto_sum_range_div_mul_pow_div_pow_sub {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (((n + 1) / k : ℕ) : ℝ) *
        (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ m - x ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ^ m))
      Filter.atTop (𝓝 ((1 / (k : ℝ) ^ m) * MultipleZeta.polylog m (x ^ k))) := by
  have hx_abs : |x| ≤ 1 := abs_le.mpr hx
  have hxk_abs : |x ^ k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx_abs
  have hpoly_base : HasSum (fun q : ℕ ↦ (x ^ k) ^ (q + 1) / ((q + 1 : ℕ) : ℝ) ^ m)
      (MultipleZeta.polylog m (x ^ k)) := by
    refine (MultipleZeta.hasSum_polylog_of_abs_le_one hm hxk_abs).congr_fun fun q ↦ ?_
    push_cast; rfl
  have hpoly := (hpoly_base.mul_left (1 / (k : ℝ) ^ m)).tendsto_sum_nat.comp
    (tendsto_nat_div_atTop hk)
  have htail : Filter.Tendsto
      (fun N : ℕ ↦ ((N / k : ℕ) : ℝ) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ) ^ m)
      Filter.atTop (𝓝 0) := by
    have hinv_zero : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N + 1 : ℕ) : ℝ))
        Filter.atTop (𝓝 0) := by
      have hcast : Filter.Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        obtain ⟨N, hN⟩ := exists_nat_ge b
        exact ⟨N, fun n hn ↦ hN.trans (by exact_mod_cast Nat.le_trans hn (Nat.le_succ n))⟩
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hcast
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hinv_zero
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hN1_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hdiv_le : ((N / k : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_le_self N k).trans (Nat.le_succ N)
    have hpow_le : ((N + 1 : ℕ) : ℝ) ^ 2 ≤ ((N + 1 : ℕ) : ℝ) ^ m := pow_le_pow_right₀ hN1_ge1 hm
    have hx_pow : |x| ^ (N + 1) ≤ 1 := pow_le_one₀ (abs_nonneg x) hx_abs
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (pow_pos hN1_pos m)]
    calc
      ((N / k : ℕ) : ℝ) * |x| ^ (N + 1) / ((N + 1 : ℕ) : ℝ) ^ m
        ≤ ((N + 1 : ℕ) : ℝ) * 1 / ((N + 1 : ℕ) : ℝ) ^ 2 :=
          div_le_div₀ (by positivity)
            (mul_le_mul hdiv_le hx_pow (by positivity) hN1_pos.le) (by positivity) hpow_le
      _ = 1 / ((N + 1 : ℕ) : ℝ) := by rw [sq]; field_simp
  have hlim := hpoly.sub htail
  rw [sub_zero] at hlim
  refine hlim.congr fun N ↦ ?_
  rw [Function.comp_apply, ← Finset.mul_sum, ← sum_range_div_mul_pow_div_pow_sub_real hk m x N]

/-- On the full closed interval `x ∈ [-1, 1]` and for every integer weight `2 ≤ m`, the partial
sums of the alternating polylogarithm telescoping floor series converge to
`-(1 / k^m) Li_m((-1)^k x^k)`. -/
theorem tendsto_sum_range_neg_one_pow_mul_div_mul_pow_div_pow_add {k m : ℕ} (hk : 1 ≤ k)
    (hm : 2 ≤ m) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (((n + 1) / k : ℕ) : ℝ) *
        (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ m + x ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ^ m))
      Filter.atTop (𝓝 (-(1 / (k : ℝ) ^ m) * MultipleZeta.polylog m ((-1 : ℝ) ^ k * x ^ k))) := by
  have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := (tendsto_sum_range_div_mul_pow_div_pow_sub hk hm hnx).neg
  have hpow : (-x) ^ k = (-1 : ℝ) ^ k * x ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
  rw [hpow, ← neg_mul] at h
  refine h.congr fun N ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [neg_eq_neg_one_mul x, mul_pow, mul_pow, pow_succ (-1 : ℝ) n, pow_succ (-1 : ℝ) (n + 1)]
  ring

/-- For `x ∈ [0, 1]`, `1 ≤ k`, and `2 ≤ m`, the polylogarithm telescoping floor series has
nonnegative terms and unconditionally sums (`HasSum`) to `(1 / k^m) Li_m(x^k)`. -/
theorem hasSum_div_mul_pow_div_pow_sub_of_mem_Icc_zero_one {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (((n + 1) / k : ℕ) : ℝ) *
        (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ m - x ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ^ m))
      ((1 / (k : ℝ) ^ m) * MultipleZeta.polylog m (x ^ k)) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ?_) _).mpr
    (tendsto_sum_range_div_mul_pow_div_pow_sub hk hm ⟨by linarith [hx.1], hx.2⟩)
  refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
  have hx_pow : x ^ (n + 2) ≤ x ^ (n + 1) := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hx.1 _) hx.2
  have hn_pow : ((n + 1 : ℕ) : ℝ) ^ m ≤ ((n + 2 : ℕ) : ℝ) ^ m :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ (n + 1)) m
  exact div_le_div₀ (pow_nonneg hx.1 _) hx_pow (by positivity) hn_pow

/-- Unconditional infinite-sum (`tsum`) evaluation of the polylogarithm telescoping floor series
on `x ∈ [0, 1]` for `1 ≤ k` and `2 ≤ m`. -/
theorem tsum_div_mul_pow_div_pow_sub_of_mem_Icc_zero_one {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑' n : ℕ, (((n + 1) / k : ℕ) : ℝ) *
        (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ m - x ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ^ m) =
      (1 / (k : ℝ) ^ m) * MultipleZeta.polylog m (x ^ k) :=
  (hasSum_div_mul_pow_div_pow_sub_of_mem_Icc_zero_one hk hm hx).tsum_eq

/-- For `x ∈ [-1, 1]`, `1 ≤ k`, and `3 ≤ m`, the polylogarithm telescoping floor series is
absolutely summable (`HasSum`) on the entire closed interval including `x = -1`. -/
theorem hasSum_div_mul_pow_div_pow_sub_of_three_le {k m : ℕ} (hk : 1 ≤ k) (hm : 3 ≤ m) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (((n + 1) / k : ℕ) : ℝ) *
        (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ m - x ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ^ m))
      ((1 / (k : ℝ) ^ m) * MultipleZeta.polylog m (x ^ k)) := by
  have hx_abs : |x| ≤ 1 := abs_le.mpr hx
  have hmaj : Summable (fun n : ℕ ↦ (2 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    have hb : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    exact ((hb.comp_injective Nat.succ_injective).mul_left 2).congr fun _ ↦ rfl
  have hsumm : Summable (fun n : ℕ ↦ (((n + 1) / k : ℕ) : ℝ) *
      (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ m - x ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ^ m)) := by
    refine Summable.of_norm_bounded hmaj fun n ↦ ?_
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hn1_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hdiv_le : (((n + 1) / k : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_le_self (n + 1) k
    have hpow1 : ((n + 1 : ℕ) : ℝ) ^ 3 ≤ ((n + 1 : ℕ) : ℝ) ^ m := pow_le_pow_right₀ hn1_ge1 hm
    have hpow2 : ((n + 1 : ℕ) : ℝ) ^ 3 ≤ ((n + 2 : ℕ) : ℝ) ^ m :=
      hpow1.trans (pow_le_pow_left₀ hn1_pos.le (by exact_mod_cast Nat.le_succ (n + 1)) m)
    have hb1 : ‖x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ m‖ ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 3 := by
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (pow_pos hn1_pos m)]
      exact div_le_div₀ zero_le_one (pow_le_one₀ (abs_nonneg x) hx_abs) (by positivity) hpow1
    have hb2 : ‖x ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ^ m‖ ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 3 := by
      have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (pow_pos hn2_pos m)]
      exact div_le_div₀ zero_le_one (pow_le_one₀ (abs_nonneg x) hx_abs) (by positivity) hpow2
    rw [norm_mul, Real.norm_natCast]
    calc
      (((n + 1) / k : ℕ) : ℝ) *
          ‖x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ m - x ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ^ m‖
        ≤ ((n + 1 : ℕ) : ℝ) *
            (‖x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ m‖ +
              ‖x ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ^ m‖) :=
          mul_le_mul hdiv_le (norm_sub_le _ _) (norm_nonneg _) hn1_pos.le
      _ ≤ ((n + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ 3 + 1 / ((n + 1 : ℕ) : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) hn1_pos.le
      _ = 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
          have : ((n + 1 : ℕ) : ℝ) ^ 3 = ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 := by ring
          rw [this]; field_simp; ring
  exact hsumm.hasSum_iff_tendsto_nat.mpr
    (tendsto_sum_range_div_mul_pow_div_pow_sub hk (by omega) hx)

/-- Alternating real polylogarithm telescoping floor series (`HasSum` form) on `x ∈ [-1, 1]` for
`1 ≤ k` and `3 ≤ m`. -/
theorem hasSum_neg_one_pow_mul_div_mul_pow_div_pow_add_of_three_le {k m : ℕ} (hk : 1 ≤ k)
    (hm : 3 ≤ m) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (((n + 1) / k : ℕ) : ℝ) *
        (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ m + x ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ^ m))
      (-(1 / (k : ℝ) ^ m) * MultipleZeta.polylog m ((-1 : ℝ) ^ k * x ^ k)) := by
  have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := (hasSum_div_mul_pow_div_pow_sub_of_three_le hk hm hnx).neg
  have hpow : (-x) ^ k = (-1 : ℝ) ^ k * x ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
  rw [hpow, ← neg_mul] at h
  exact h.congr_fun fun n ↦ by
    rw [neg_eq_neg_one_mul x, mul_pow, mul_pow, pow_succ (-1 : ℝ) n, pow_succ (-1 : ℝ) (n + 1)]
    ring

/-- Real boundary counterexample at `k = 1`, `m = 1`, and `x = 1` (`1 ∈ [-1, 1]`): the series is
not summable. -/
theorem not_summable_div_one_mul_pow_div_pow_sub_one :
    ¬ Summable (fun n : ℕ ↦ (((n + 1) / 1 : ℕ) : ℝ) *
        ((1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 1 -
          (1 : ℝ) ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ^ 1)) := by
  intro h
  have hcongr : (fun n : ℕ ↦ (((n + 1) / 1 : ℕ) : ℝ) *
      ((1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 1 -
        (1 : ℝ) ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ^ 1)) =
      fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ) := by
    ext n
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.div_one, one_pow, one_pow, pow_one, pow_one]
    have hcast : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    field_simp
    rw [hcast]
    ring
  rw [hcongr] at h
  exact Real.not_summable_one_div_natCast ((_root_.summable_nat_add_iff 2).mp h)

/-- At `k = 1`, `m = 1`, and `x = 1`, the partial sums of the polylogarithm telescoping floor
series diverge to `+∞`. -/
theorem tendsto_sum_range_div_one_mul_pow_div_pow_sub_one_atTop :
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (((n + 1) / 1 : ℕ) : ℝ) *
        ((1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 1 -
          (1 : ℝ) ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ^ 1))
      Filter.atTop Filter.atTop := by
  refine not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n ↦ ?_) |>.mp
    not_summable_div_one_mul_pow_div_pow_sub_one
  rw [Nat.div_one, one_pow, one_pow, pow_one, pow_one]
  refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ (n + 1))

/-- Real Riemann zeta floor-series representation (`HasSum` form) for `1 ≤ k` and `2 ≤ m`. -/
theorem hasSum_div_mul_pow_sub_div_pow_mul_polylog_one {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) :
    HasSum (fun n : ℕ ↦ (((n + 1) / k : ℕ) : ℝ) *
        ((((n + 2 : ℕ) : ℝ) ^ m - ((n + 1 : ℕ) : ℝ) ^ m) /
          (((n + 1 : ℕ) : ℝ) ^ m * ((n + 2 : ℕ) : ℝ) ^ m)))
      ((1 / (k : ℝ) ^ m) * MultipleZeta.polylog m 1) := by
  have h := hasSum_div_mul_pow_div_pow_sub_of_mem_Icc_zero_one hk hm (x := 1) ⟨zero_le_one, le_rfl⟩
  rw [one_pow] at h
  refine h.congr_fun fun n ↦ ?_
  have hn1 : ((n + 1 : ℕ) : ℝ) ^ m ≠ 0 := by positivity
  have hn2 : ((n + 2 : ℕ) : ℝ) ^ m ≠ 0 := by positivity
  rw [one_pow, one_pow]
  congr 1
  field_simp

/-- Real Riemann zeta floor-series representation: for `1 ≤ k` and `2 ≤ m`,
`Li_m(1) = k^m ∑' n, ⌊(n + 1) / k⌋ * (((n + 2)^m - (n + 1)^m) / ((n + 1)^m * (n + 2)^m))`. -/
theorem polylog_one_eq_pow_mul_tsum_div {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) :
    MultipleZeta.polylog m 1 =
      (k : ℝ) ^ m * ∑' n : ℕ, (((n + 1) / k : ℕ) : ℝ) *
        ((((n + 2 : ℕ) : ℝ) ^ m - ((n + 1 : ℕ) : ℝ) ^ m) /
          (((n + 1 : ℕ) : ℝ) ^ m * ((n + 2 : ℕ) : ℝ) ^ m)) := by
  rw [(hasSum_div_mul_pow_sub_div_pow_mul_polylog_one hk hm).tsum_eq]
  have hk_ne : (k : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))
  field_simp

/-! ### Harmonic-polylogarithm floor series and $\zeta(3)$ evaluation -/

/-- Harmonic-polylogarithm floor power series (`HasSum` form): for `1 ≤ k` and `z ∈ (0, 1)`,
`∑_{n = 0}^∞ H_{⌊n / k⌋} z^{n + k} / (⌊n / k⌋ + 1)^2` evaluates in closed form in terms of `log z`,
`log(1 - z^k)`, `Li_2(1 - z^k)`, `Li_3(1 - z^k)`, and `Li_3(1)`. -/
theorem hasSum_harmonic_div_mul_pow_div_succ_sq {k : ℕ} (hk : 1 ≤ k) {z : ℝ}
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (harmonic (n / k) : ℝ) * z ^ (n + k) / (((n / k : ℕ) : ℝ) + 1) ^ 2)
      ((1 - z ^ k) / (1 - z) *
        ((k : ℝ) / 2 * Real.log z * (Real.log (1 - z ^ k)) ^ 2 +
          Real.log (1 - z ^ k) * MultipleZeta.polylog 2 (1 - z ^ k) -
          MultipleZeta.polylog 3 (1 - z ^ k) + MultipleZeta.polylog 3 1)) := by
  have hzk : z ^ k ∈ Set.Ioo (0 : ℝ) 1 := ⟨pow_pos hz.1 k, pow_lt_one₀ hz.1.le hz.2 (by omega)⟩
  have hlewin := MultipleZeta.hasSum_harmonic_mul_pow_div_succ_sq hzk
  have hbase : HasSum
      (fun q : ℕ ↦ ((harmonic q : ℝ) * z ^ k / ((q + 1 : ℝ) ^ 2)) * (z ^ k) ^ q)
      ((k : ℝ) / 2 * Real.log z * (Real.log (1 - z ^ k)) ^ 2 +
        Real.log (1 - z ^ k) * MultipleZeta.polylog 2 (1 - z ^ k) -
        MultipleZeta.polylog 3 (1 - z ^ k) + MultipleZeta.polylog 3 1) := by
    have hrhs : (1 / 2) * Real.log (z ^ k) * (Real.log (1 - z ^ k)) ^ 2 +
        Real.log (1 - z ^ k) * MultipleZeta.polylog 2 (1 - z ^ k) -
        MultipleZeta.polylog 3 (1 - z ^ k) + MultipleZeta.polylog 3 1 =
        (k : ℝ) / 2 * Real.log z * (Real.log (1 - z ^ k)) ^ 2 +
          Real.log (1 - z ^ k) * MultipleZeta.polylog 2 (1 - z ^ k) -
          MultipleZeta.polylog 3 (1 - z ^ k) + MultipleZeta.polylog 3 1 := by
      rw [Real.log_pow]; ring
    rw [hrhs] at hlewin
    exact hlewin.congr_fun fun q ↦ by rw [pow_succ' (z ^ k) q]; ring
  have hz_norm : ‖z‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hz.1]; exact hz.2
  refine (hasSum_div_mul_pow (𝕜 := ℝ) hk hz_norm hbase).congr_fun fun n ↦ ?_
  rw [pow_add z n k]
  ring

/-- Infinite-sum (`tsum`) form of the harmonic-polylogarithm floor power series for `1 ≤ k` and
`z ∈ (0, 1)`. -/
theorem tsum_harmonic_div_mul_pow_div_succ_sq {k : ℕ} (hk : 1 ≤ k) {z : ℝ}
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ∑' n : ℕ, (harmonic (n / k) : ℝ) * z ^ (n + k) / (((n / k : ℕ) : ℝ) + 1) ^ 2 =
      (1 - z ^ k) / (1 - z) *
        ((k : ℝ) / 2 * Real.log z * (Real.log (1 - z ^ k)) ^ 2 +
          Real.log (1 - z ^ k) * MultipleZeta.polylog 2 (1 - z ^ k) -
          MultipleZeta.polylog 3 (1 - z ^ k) + MultipleZeta.polylog 3 1) :=
  (hasSum_harmonic_div_mul_pow_div_succ_sq hk hz).tsum_eq

/-- Infinite-sum (`tsum`) form of the harmonic-polylogarithm floor power series expressed directly
in terms of `(riemannZeta 3).re` for `1 ≤ k` and `z ∈ (0, 1)`. -/
theorem tsum_harmonic_div_mul_pow_div_succ_sq_re_riemannZeta {k : ℕ} (hk : 1 ≤ k) {z : ℝ}
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ∑' n : ℕ, (harmonic (n / k) : ℝ) * z ^ (n + k) / (((n / k : ℕ) : ℝ) + 1) ^ 2 =
      (1 - z ^ k) / (1 - z) *
        ((k : ℝ) / 2 * Real.log z * (Real.log (1 - z ^ k)) ^ 2 +
          Real.log (1 - z ^ k) * MultipleZeta.polylog 2 (1 - z ^ k) -
          MultipleZeta.polylog 3 (1 - z ^ k) + (riemannZeta 3).re) := by
  have hzeta : MultipleZeta.polylog 3 1 = (riemannZeta 3).re := by
    have h := congrArg Complex.re (MultipleZeta.polylog_one_eq_riemannZeta (k := 3) (by omega))
    simpa using h
  rw [tsum_harmonic_div_mul_pow_div_succ_sq hk hz, hzeta]

/-- Exact `HasSum` evaluation of the half-integer harmonic floor series at `z = 1 / √2`. -/
theorem hasSum_harmonic_div_two_div_sqrt_two_pow :
    HasSum (fun n : ℕ ↦ (harmonic ((n + 1) / 2) : ℝ) /
        ((√2) ^ (n + 1) * ((((n + 1) + 2) / 2 : ℕ) : ℝ) ^ 2))
      ((MultipleZeta.polylog 3 1 - 4 / 3 * (Real.log 2) ^ 3) / (4 * (2 - √2))) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : (0 : ℝ) < √2 := by positivity
  have h2gt1 : 1 < √2 := by nlinarith
  have hz_mem : (1 / √2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one h2pos).mpr h2gt1⟩
  have hmain := hasSum_harmonic_div_mul_pow_div_succ_sq (k := 2) (by omega) hz_mem
  have hshift := ((hasSum_nat_add_iff' 1).mpr hmain).mul_left 2
  have hz_sq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, h2]
  have h1z_sq : 1 - (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [hz_sq]; norm_num
  have hlog_sqrt2 : Real.log (√2) = Real.log 2 / 2 := by
    have hp := Real.log_pow (√2) 2
    rw [h2] at hp; push_cast at hp; linarith
  have hlog_z : Real.log (1 / √2 : ℝ) = -(Real.log 2 / 2) := by
    rw [one_div, Real.log_inv, hlog_sqrt2]
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have h2sub_ne : (2 : ℝ) - √2 ≠ 0 := by nlinarith
  have h1sub_ne : (1 : ℝ) - 1 / √2 ≠ 0 := by linarith [hz_mem.2]
  have hfrac : (1 - (1 / √2 : ℝ) ^ 2) / (1 - 1 / √2) = 1 / (2 - √2) := by
    rw [h1z_sq, show (1 - 1 / √2 : ℝ) = (2 - √2) / 2 by field_simp; linear_combination h2]
    field_simp [h2sub_ne]
  have hrhs : 2 * ((1 - (1 / √2 : ℝ) ^ 2) / (1 - 1 / √2) *
      (((2 : ℕ) : ℝ) / 2 * Real.log (1 / √2) * (Real.log (1 - (1 / √2 : ℝ) ^ 2)) ^ 2 +
        Real.log (1 - (1 / √2 : ℝ) ^ 2) * MultipleZeta.polylog 2 (1 - (1 / √2 : ℝ) ^ 2) -
        MultipleZeta.polylog 3 (1 - (1 / √2 : ℝ) ^ 2) + MultipleZeta.polylog 3 1) -
      ∑ i ∈ Finset.range 1, (harmonic (i / 2) : ℝ) * (1 / √2 : ℝ) ^ (i + 2) /
        (((i / 2 : ℕ) : ℝ) + 1) ^ 2) =
      (MultipleZeta.polylog 3 1 - 4 / 3 * (Real.log 2) ^ 3) / (4 * (2 - √2)) := by
    simp only [Finset.sum_range_one, Nat.zero_div, harmonic_zero, Rat.cast_zero, zero_mul,
      zero_div, sub_zero, Nat.cast_ofNat]
    rw [hfrac, h1z_sq, hlog_z, hlog_half, MultipleZeta.polylog_two_one_half,
      MultipleZeta.polylog_three_one_half, MultipleZeta.polylog_two_one]
    field_simp [h2sub_ne]
    ring
  rw [hrhs] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  have hdiv_succ : (((n + 1) + 2) / 2 : ℕ) = (n + 1) / 2 + 1 :=
    Nat.add_div_right (n + 1) (by omega)
  rw [hdiv_succ, Nat.cast_add, Nat.cast_one, show n + 1 + 2 = (n + 1) + 2 from rfl,
    pow_add (1 / √2 : ℝ) (n + 1) 2, hz_sq, one_div_pow]
  field_simp

/-- Representation of $\zeta(3)$ (`MultipleZeta.polylog 3 1`) via the harmonic floor series at
`z = 1 / √2`:
`Li_3(1) = 4 (2 - √2) ∑_{n = 1}^∞ H_{⌊n / 2⌋} / ((√2)^n ⌊(n + 2) / 2⌋^2) + (4 / 3) (log 2)^3`. -/
theorem polylog_three_one_eq_harmonic_floor_series :
    MultipleZeta.polylog 3 1 =
      4 * (2 - √2) *
        (∑' n : ℕ, (harmonic ((n + 1) / 2) : ℝ) /
          ((√2) ^ (n + 1) * ((((n + 1) + 2) / 2 : ℕ) : ℝ) ^ 2)) +
      4 / 3 * (Real.log 2) ^ 3 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : (0 : ℝ) < √2 := by positivity
  have h2sub_ne : (2 : ℝ) - √2 ≠ 0 := by nlinarith
  rw [hasSum_harmonic_div_two_div_sqrt_two_pow.tsum_eq]
  field_simp [h2sub_ne]
  ring

/-! ### Alternating floor partial sums for even divisors (Lemma 8, lines 534–537) -/

private theorem two_mul_add_one_div_of_even {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k) (M : ℕ) :
    (2 * M + 1) / k = (2 * M) / k := by
  obtain ⟨j, rfl⟩ := hk_even
  have hj : 1 ≤ j := by omega
  have hlt : 2 * (M % j) + 1 < 2 * j := by
    have := Nat.mod_lt M hj
    omega
  have hmod : M = j * (M / j) + M % j := (Nat.div_add_mod M j).symm
  have h2M : 2 * M = 2 * j * (M / j) + 2 * (M % j) := by
    have hmul := congrArg (2 * ·) hmod
    simpa [mul_add, mul_assoc] using hmul
  have h2M1 : 2 * M + 1 = 2 * j * (M / j) + (2 * (M % j) + 1) := by omega
  rw [show j + j = 2 * j by omega, h2M1, h2M,
    Nat.mul_add_div (by omega : 0 < 2 * j), Nat.mul_add_div (by omega : 0 < 2 * j),
    Nat.div_eq_of_lt hlt, Nat.div_eq_of_lt (by omega : 2 * (M % j) < 2 * j)]

/-- For a positive even integer `k`, every even partial sum `∑_{n < 2 M} (-1)^n a (n / k)`
vanishes identically. -/
theorem sum_range_two_mul_neg_one_pow_mul_div {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k)
    (a : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Finset.range (2 * M), (-1 : ℝ) ^ n * a (n / k) = 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, zero_add, two_mul_add_one_div_of_even hk_pos hk_even M, pow_add (-1 : ℝ) (2 * M) 1,
      pow_mul (-1 : ℝ) 2 M, neg_one_sq, one_pow, pow_one]
    ring

/-- For a positive even integer `k`, every odd partial sum `∑_{n < 2 M + 1} (-1)^n a (n / k)`
equals `a ((2 * M) / k)`. -/
theorem sum_range_two_mul_add_one_neg_one_pow_mul_div {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k)
    (a : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Finset.range (2 * M + 1), (-1 : ℝ) ^ n * a (n / k) = a ((2 * M) / k) := by
  rw [Finset.sum_range_succ, sum_range_two_mul_neg_one_pow_mul_div hk_pos hk_even a M, zero_add,
    pow_mul (-1 : ℝ) 2 M, neg_one_sq, one_pow, one_mul]

/-- Sharp characterization of alternating even-divisor floor-series convergence: for a positive
even integer `k`, the partial sums `∑_{n < N} (-1)^n a (n / k)` converge to `0` if and only if
`(a_n)` itself converges to `0` (not merely to an arbitrary limit). -/
theorem tendsto_sum_range_neg_one_pow_mul_div_zero_iff {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k)
    (a : ℕ → ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * a (n / k))
      Filter.atTop (𝓝 0) ↔
      Filter.Tendsto a Filter.atTop (𝓝 0) := by
  constructor
  · intro hS
    obtain ⟨j, hj_eq⟩ := hk_even
    have hsub_tend : Filter.Tendsto (fun m : ℕ ↦ k * m + 1) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨b, fun m hm ↦ ?_⟩
      nlinarith
    refine (hS.comp hsub_tend).congr fun m ↦ ?_
    dsimp [Function.comp_def]
    have h2 : k * m = 2 * (j * m) := by rw [hj_eq]; ring
    rw [h2, sum_range_two_mul_add_one_neg_one_pow_mul_div hk_pos ⟨j, hj_eq⟩ a (j * m), ← h2,
      Nat.mul_div_right m hk_pos]
  · intro ha
    have hnorm_a : Filter.Tendsto (fun N : ℕ ↦ ‖a (N / k)‖) Filter.atTop (𝓝 0) := by
      simpa only [norm_zero, Function.comp_def] using ha.norm.comp (tendsto_nat_div_atTop hk_pos)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hnorm_a
    rcases N.even_or_odd' with ⟨M, rfl | rfl⟩
    · rw [sum_range_two_mul_neg_one_pow_mul_div hk_pos hk_even a M, norm_zero]
      exact norm_nonneg _
    · rw [sum_range_two_mul_add_one_neg_one_pow_mul_div hk_pos hk_even a M,
        two_mul_add_one_div_of_even hk_pos hk_even M]

/-- Counterexample showing that convergence of `a` does not imply vanishing of
`∑ (-1)^n a (n / k)`: for `k = 2` (`1 ≤ 2`, `Even 2`), the constant sequence `a = fun _ ↦ 1`
converges to `1`, yet the partial sums `∑_{n < N} (-1)^n a (n / 2)` do not converge to `0`
(oscillating between `0` and `1`). -/
theorem not_tendsto_sum_range_neg_one_pow_const_one_div_two :
    Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (𝓝 1) ∧
      ¬ Filter.Tendsto
          (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (fun _ : ℕ ↦ (1 : ℝ)) (n / 2))
          Filter.atTop (𝓝 0) := by
  refine ⟨tendsto_const_nhds, fun h ↦ ?_⟩
  have ha0 := (tendsto_sum_range_neg_one_pow_mul_div_zero_iff (k := 2) (by omega)
    (by decide) (fun _ : ℕ ↦ (1 : ℝ))).mp h
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ha0
  norm_num at h10

/-! ### Fibonacci and Lucas parity floor series (Example 4, lines 542–552) -/

private theorem fib_cast_le_two_mul_goldenRatio_pow (n : ℕ) :
    (Nat.fib n : ℝ) ≤ 2 * φ ^ n := by
  rw [Real.coe_fib_eq]
  have h5 : 1 ≤ √5 := by
    have hsq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hp : 0 < √5 := by positivity
    nlinarith
  have hpsi : |ψ| ≤ 1 := by
    rw [abs_le]
    have hsq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hp : 0 < √5 := by positivity
    dsimp [Real.goldenConj]
    constructor <;> nlinarith
  have h1 : (1 : ℝ) ≤ φ ^ n := one_le_pow₀ Real.one_lt_goldenRatio.le
  have hpsi_pow : -ψ ^ n ≤ φ ^ n := by
    have habs : |ψ ^ n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg ψ) hpsi
    linarith [neg_abs_le (ψ ^ n)]
  have hnum_nonneg : 0 ≤ φ ^ n - ψ ^ n := by
    have hfib_nonneg : (0 : ℝ) ≤ (Nat.fib n : ℝ) := Nat.cast_nonneg _
    rw [Real.coe_fib_eq] at hfib_nonneg
    exact (div_nonneg_iff.mp hfib_nonneg).resolve_right (fun hc ↦ by linarith [hc.2]) |>.1
  calc
    (φ ^ n - ψ ^ n) / √5 ≤ (φ ^ n - ψ ^ n) / 1 :=
      div_le_div_of_nonneg_left hnum_nonneg zero_lt_one h5
    _ ≤ 2 * φ ^ n := by linarith

private theorem lucas_cast_le_two_mul_goldenRatio_pow (n : ℕ) :
    (Nat.lucas n : ℝ) ≤ 2 * φ ^ n := by
  rw [Real.coe_lucas_eq]
  have hpsi : |ψ| ≤ 1 := by
    rw [abs_le]
    have hsq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hp : 0 < √5 := by positivity
    dsimp [Real.goldenConj]
    constructor <;> nlinarith
  have habs : ψ ^ n ≤ 1 :=
    (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg ψ) hpsi)
  have h1 : (1 : ℝ) ≤ φ ^ n := one_le_pow₀ Real.one_lt_goldenRatio.le
  linarith

private theorem summable_fib_mul_pow_of_lt {m : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc : φ ^ m * c < 1) :
    Summable (fun q : ℕ ↦ (Nat.fib (m * q) : ℝ) * c ^ q) := by
  have hmaj : Summable (fun q : ℕ ↦ 2 * (φ ^ m * c) ^ q) :=
    (summable_geometric_of_lt_one (mul_nonneg (pow_nonneg Real.goldenRatio_pos.le m) hc0)
      hc).mul_left 2
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_) hmaj
  calc
    (Nat.fib (m * q) : ℝ) * c ^ q ≤ (2 * φ ^ (m * q)) * c ^ q :=
      mul_le_mul_of_nonneg_right (fib_cast_le_two_mul_goldenRatio_pow (m * q)) (pow_nonneg hc0 q)
    _ = 2 * (φ ^ m * c) ^ q := by rw [pow_mul, mul_pow]; ring

private theorem summable_lucas_mul_pow_of_lt {m : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc : φ ^ m * c < 1) :
    Summable (fun q : ℕ ↦ (Nat.lucas (m * q) : ℝ) * c ^ q) := by
  have hmaj : Summable (fun q : ℕ ↦ 2 * (φ ^ m * c) ^ q) :=
    (summable_geometric_of_lt_one (mul_nonneg (pow_nonneg Real.goldenRatio_pos.le m) hc0)
      hc).mul_left 2
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_) hmaj
  calc
    (Nat.lucas (m * q) : ℝ) * c ^ q ≤ (2 * φ ^ (m * q)) * c ^ q :=
      mul_le_mul_of_nonneg_right (lucas_cast_le_two_mul_goldenRatio_pow (m * q)) (pow_nonneg hc0 q)
    _ = 2 * (φ ^ m * c) ^ q := by rw [pow_mul, mul_pow]; ring

private theorem summable_mul_fib_mul_pow_of_lt {c : ℝ} (hc0 : 0 ≤ c) (hc : φ * c < 1) :
    Summable (fun q : ℕ ↦ ((q : ℝ) * (Nat.fib q : ℝ)) * c ^ q) := by
  have hbase : Summable (fun q : ℕ ↦ (q : ℝ) ^ 1 * (φ * c) ^ q) :=
    summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg Real.goldenRatio_pos.le hc0)])
  have hmaj : Summable (fun q : ℕ ↦ 2 * ((q : ℝ) ^ 1 * (φ * c) ^ q)) := hbase.mul_left 2
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_) hmaj
  calc
    ((q : ℝ) * (Nat.fib q : ℝ)) * c ^ q ≤ ((q : ℝ) * (2 * φ ^ q)) * c ^ q :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (fib_cast_le_two_mul_goldenRatio_pow q) (Nat.cast_nonneg q))
        (pow_nonneg hc0 q)
    _ = 2 * ((q : ℝ) ^ 1 * (φ * c) ^ q) := by rw [pow_one, mul_pow]; ring

private theorem summable_mul_lucas_mul_pow_of_lt {c : ℝ} (hc0 : 0 ≤ c) (hc : φ * c < 1) :
    Summable (fun q : ℕ ↦ ((q : ℝ) * (Nat.lucas q : ℝ)) * c ^ q) := by
  have hbase : Summable (fun q : ℕ ↦ (q : ℝ) ^ 1 * (φ * c) ^ q) :=
    summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg Real.goldenRatio_pos.le hc0)])
  have hmaj : Summable (fun q : ℕ ↦ 2 * ((q : ℝ) ^ 1 * (φ * c) ^ q)) := hbase.mul_left 2
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_) hmaj
  calc
    ((q : ℝ) * (Nat.lucas q : ℝ)) * c ^ q ≤ ((q : ℝ) * (2 * φ ^ q)) * c ^ q :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (lucas_cast_le_two_mul_goldenRatio_pow q) (Nat.cast_nonneg q))
        (pow_nonneg hc0 q)
    _ = 2 * ((q : ℝ) ^ 1 * (φ * c) ^ q) := by rw [pow_one, mul_pow]; ring

/-- Fibonacci parity floor series at `z = 1 / 2` starting at `n = 0` (`HasSum` form). -/
theorem hasSum_one_sub_three_neg_one_pow_div_two_pow_fib {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (1 - 3 * (-1 : ℝ) ^ n) / (2 : ℝ) ^ n *
        (Nat.fib (n / (2 * k)) : ℝ)) 0 := by
  have hc : φ ^ 1 * ((1 / 2 : ℝ) ^ (2 * k)) < 1 := by
    have hpow : (1 / 2 : ℝ) ^ (2 * k) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpow' : (1 / 2 : ℝ) ^ (2 * k) ≤ 1 / 4 := by norm_num at hpow; exact hpow
    have hlt := Real.goldenRatio_lt_two
    rw [pow_one]
    nlinarith [Real.goldenRatio_pos]
  have ha : Summable (fun q : ℕ ↦ (Nat.fib q : ℝ) * ((1 / 2 : ℝ) ^ (2 * k)) ^ q) := by
    simpa only [one_mul] using summable_fib_mul_pow_of_lt (m := 1) (by positivity) hc
  have h := (hasSum_one_sub_sub_one_add_mul_neg_one_pow_div_mul_pow (𝕜 := ℝ)
    (k := 2 * k) (by omega) (even_two_mul k) (z := (1 / 2 : ℝ)) (by norm_num) ha).mul_left 2
  rw [mul_zero] at h
  exact h.congr_fun fun n ↦ by rw [one_div_pow]; ring

/-- Fibonacci parity floor series at `z = 1 / 2` starting at `n = 1` (`HasSum` form). -/
theorem hasSum_one_sub_three_neg_one_pow_div_two_pow_fib_succ {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (1 - 3 * (-1 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ (n + 1) *
        (Nat.fib ((n + 1) / (2 * k)) : ℝ)) 0 := by
  simpa using (hasSum_nat_add_iff' 1).mpr (hasSum_one_sub_three_neg_one_pow_div_two_pow_fib hk)

/-- Infinite-sum (`tsum`) evaluation of `∑_{n = 1}^∞ ((1 - 3(-1)^n) / 2^n) F_{⌊n / (2k)⌋} = 0` for
`1 ≤ k`. -/
theorem tsum_one_sub_three_neg_one_pow_div_two_pow_fib_succ {k : ℕ} (hk : 1 ≤ k) :
    ∑' n : ℕ, (1 - 3 * (-1 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ (n + 1) *
        (Nat.fib ((n + 1) / (2 * k)) : ℝ) = 0 :=
  (hasSum_one_sub_three_neg_one_pow_div_two_pow_fib_succ hk).tsum_eq

/-- Lucas parity floor series at `z = 1 / 2` starting at `n = 0` (`HasSum` form): sums to `0` for
every `1 ≤ k`. -/
theorem hasSum_one_sub_three_neg_one_pow_div_two_pow_lucas {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (1 - 3 * (-1 : ℝ) ^ n) / (2 : ℝ) ^ n *
        (Nat.lucas (n / (2 * k)) : ℝ)) 0 := by
  have hc : φ ^ 1 * ((1 / 2 : ℝ) ^ (2 * k)) < 1 := by
    have hpow : (1 / 2 : ℝ) ^ (2 * k) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpow' : (1 / 2 : ℝ) ^ (2 * k) ≤ 1 / 4 := by norm_num at hpow; exact hpow
    have hlt := Real.goldenRatio_lt_two
    rw [pow_one]
    nlinarith [Real.goldenRatio_pos]
  have ha : Summable (fun q : ℕ ↦ (Nat.lucas q : ℝ) * ((1 / 2 : ℝ) ^ (2 * k)) ^ q) := by
    simpa only [one_mul] using summable_lucas_mul_pow_of_lt (m := 1) (by positivity) hc
  have h := (hasSum_one_sub_sub_one_add_mul_neg_one_pow_div_mul_pow (𝕜 := ℝ)
    (k := 2 * k) (by omega) (even_two_mul k) (z := (1 / 2 : ℝ)) (by norm_num) ha).mul_left 2
  rw [mul_zero] at h
  exact h.congr_fun fun n ↦ by rw [one_div_pow]; ring

/-- Starting at `n = 1` instead of `n = 0` omits `(1 - 3) L_0 = -4`, so the `n ≥ 1` Lucas series
`∑_{n ≥ 1} ((1 - 3 (-1)^n) / 2^n) L_{⌊n / (2k)⌋}` evaluates to `4` (`HasSum` form). -/
theorem hasSum_one_sub_three_neg_one_pow_div_two_pow_lucas_succ {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (1 - 3 * (-1 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ (n + 1) *
        (Nat.lucas ((n + 1) / (2 * k)) : ℝ)) 4 := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_one_sub_three_neg_one_pow_div_two_pow_lucas hk)
  simp only [Finset.sum_range_one, pow_zero, mul_one, div_one, Nat.zero_div,
    Nat.lucas_zero, Nat.cast_ofNat] at h
  norm_num at h
  exact h

/-- Counterexample witness at `k = 1` for the `n ≥ 1` Lucas series at divisor `2^n`:
the infinite sum equals `4 ≠ 0`. -/
theorem tsum_one_sub_three_neg_one_pow_div_two_pow_lucas_succ_ne_zero :
    (∑' n : ℕ, (1 - 3 * (-1 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ (n + 1) *
        (Nat.lucas ((n + 1) / (2 * 1)) : ℝ)) ≠ 0 := by
  rw [(hasSum_one_sub_three_neg_one_pow_div_two_pow_lucas_succ (k := 1) le_rfl).tsum_eq]
  norm_num

/-- Floor-weighted Fibonacci parity series at `z = 1 / 3` starting at `n = 0` (`HasSum` form). -/
theorem hasSum_one_sub_two_neg_one_pow_div_three_pow_mul_fib {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (1 - 2 * (-1 : ℝ) ^ n) / (3 : ℝ) ^ n *
        ((n / (2 * k) : ℕ) : ℝ) * (Nat.fib (n / (2 * k)) : ℝ)) 0 := by
  have hc : φ * ((1 / 3 : ℝ) ^ (2 * k)) < 1 := by
    have hpow : (1 / 3 : ℝ) ^ (2 * k) ≤ (1 / 3 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpow' : (1 / 3 : ℝ) ^ (2 * k) ≤ 1 / 9 := by norm_num at hpow; exact hpow
    have hlt := Real.goldenRatio_lt_two
    nlinarith [Real.goldenRatio_pos]
  have ha := summable_mul_fib_mul_pow_of_lt (by positivity) hc
  have h := (hasSum_one_sub_sub_one_add_mul_neg_one_pow_div_mul_pow (𝕜 := ℝ)
    (k := 2 * k) (by omega) (even_two_mul k) (z := (1 / 3 : ℝ)) (by norm_num) ha).mul_left (3 / 2)
  rw [mul_zero] at h
  exact h.congr_fun fun n ↦ by rw [one_div_pow]; ring

/-- Floor-weighted Fibonacci parity series at `z = 1 / 3` starting at `n = 1` (`HasSum` form). -/
theorem hasSum_one_sub_two_neg_one_pow_div_three_pow_mul_fib_succ {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (1 - 2 * (-1 : ℝ) ^ (n + 1)) / (3 : ℝ) ^ (n + 1) *
        (((n + 1) / (2 * k) : ℕ) : ℝ) * (Nat.fib ((n + 1) / (2 * k)) : ℝ)) 0 := by
  simpa using (hasSum_nat_add_iff' 1).mpr
    (hasSum_one_sub_two_neg_one_pow_div_three_pow_mul_fib hk)

/-- Infinite-sum (`tsum`) evaluation of
`∑_{n = 1}^∞ ((1 - 2(-1)^n) / 3^n) ⌊n / (2k)⌋ F_{⌊n / (2k)⌋} = 0` for `1 ≤ k`. -/
theorem tsum_one_sub_two_neg_one_pow_div_three_pow_mul_fib_succ {k : ℕ} (hk : 1 ≤ k) :
    ∑' n : ℕ, (1 - 2 * (-1 : ℝ) ^ (n + 1)) / (3 : ℝ) ^ (n + 1) *
        (((n + 1) / (2 * k) : ℕ) : ℝ) * (Nat.fib ((n + 1) / (2 * k)) : ℝ) = 0 :=
  (hasSum_one_sub_two_neg_one_pow_div_three_pow_mul_fib_succ hk).tsum_eq

/-- Floor-weighted Lucas parity series at `z = 1 / 3` starting at `n = 0` (`HasSum` form). -/
theorem hasSum_one_sub_two_neg_one_pow_div_three_pow_mul_lucas {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (1 - 2 * (-1 : ℝ) ^ n) / (3 : ℝ) ^ n *
        ((n / (2 * k) : ℕ) : ℝ) * (Nat.lucas (n / (2 * k)) : ℝ)) 0 := by
  have hc : φ * ((1 / 3 : ℝ) ^ (2 * k)) < 1 := by
    have hpow : (1 / 3 : ℝ) ^ (2 * k) ≤ (1 / 3 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpow' : (1 / 3 : ℝ) ^ (2 * k) ≤ 1 / 9 := by norm_num at hpow; exact hpow
    have hlt := Real.goldenRatio_lt_two
    nlinarith [Real.goldenRatio_pos]
  have ha := summable_mul_lucas_mul_pow_of_lt (by positivity) hc
  have h := (hasSum_one_sub_sub_one_add_mul_neg_one_pow_div_mul_pow (𝕜 := ℝ)
    (k := 2 * k) (by omega) (even_two_mul k) (z := (1 / 3 : ℝ)) (by norm_num) ha).mul_left (3 / 2)
  rw [mul_zero] at h
  exact h.congr_fun fun n ↦ by rw [one_div_pow]; ring

/-- Floor-weighted Lucas parity series at `z = 1 / 3` starting at `n = 1` (`HasSum` form). -/
theorem hasSum_one_sub_two_neg_one_pow_div_three_pow_mul_lucas_succ {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (1 - 2 * (-1 : ℝ) ^ (n + 1)) / (3 : ℝ) ^ (n + 1) *
        (((n + 1) / (2 * k) : ℕ) : ℝ) * (Nat.lucas ((n + 1) / (2 * k)) : ℝ)) 0 := by
  simpa using (hasSum_nat_add_iff' 1).mpr
    (hasSum_one_sub_two_neg_one_pow_div_three_pow_mul_lucas hk)

/-- Infinite-sum (`tsum`) evaluation of
`∑_{n = 1}^∞ ((1 - 2(-1)^n) / 3^n) ⌊n / (2k)⌋ L_{⌊n / (2k)⌋} = 0` for `1 ≤ k`. -/
theorem tsum_one_sub_two_neg_one_pow_div_three_pow_mul_lucas_succ {k : ℕ} (hk : 1 ≤ k) :
    ∑' n : ℕ, (1 - 2 * (-1 : ℝ) ^ (n + 1)) / (3 : ℝ) ^ (n + 1) *
        (((n + 1) / (2 * k) : ℕ) : ℝ) * (Nat.lucas ((n + 1) / (2 * k)) : ℝ) = 0 :=
  (hasSum_one_sub_two_neg_one_pow_div_three_pow_mul_lucas_succ hk).tsum_eq

/-- Scaled-index Fibonacci parity series at `z = 1 / 4` starting at `n = 0` (`HasSum` form). -/
theorem hasSum_three_sub_five_neg_one_pow_div_four_pow_fib {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (3 - 5 * (-1 : ℝ) ^ n) / (4 : ℝ) ^ n *
        (Nat.fib (k * (n / (2 * k))) : ℝ)) 0 := by
  have hc : φ ^ k * ((1 / 4 : ℝ) ^ (2 * k)) < 1 := by
    have heq : φ ^ k * ((1 / 4 : ℝ) ^ (2 * k)) = (φ / 16) ^ k := by
      rw [pow_mul (1 / 4 : ℝ) 2 k, ← mul_pow]
      congr 1
      ring
    rw [heq]
    have hlt := Real.goldenRatio_lt_two
    exact pow_lt_one₀ (by positivity) (by linarith) (by omega)
  have ha := summable_fib_mul_pow_of_lt (m := k) (by positivity) hc
  have h := (hasSum_one_sub_sub_one_add_mul_neg_one_pow_div_mul_pow (𝕜 := ℝ)
    (k := 2 * k) (by omega) (even_two_mul k) (z := (1 / 4 : ℝ)) (by norm_num) ha).mul_left 4
  rw [mul_zero] at h
  exact h.congr_fun fun n ↦ by rw [one_div_pow]; ring

/-- Scaled-index Fibonacci parity series at `z = 1 / 4` starting at `n = 1` (`HasSum` form). -/
theorem hasSum_three_sub_five_neg_one_pow_div_four_pow_fib_succ {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (3 - 5 * (-1 : ℝ) ^ (n + 1)) / (4 : ℝ) ^ (n + 1) *
        (Nat.fib (k * ((n + 1) / (2 * k))) : ℝ)) 0 := by
  simpa using (hasSum_nat_add_iff' 1).mpr (hasSum_three_sub_five_neg_one_pow_div_four_pow_fib hk)

/-- Infinite-sum (`tsum`) evaluation of `∑_{n = 1}^∞ ((3 - 5(-1)^n) / 4^n) F_{k ⌊n / (2k)⌋} = 0`
for `1 ≤ k`. -/
theorem tsum_three_sub_five_neg_one_pow_div_four_pow_fib_succ {k : ℕ} (hk : 1 ≤ k) :
    ∑' n : ℕ, (3 - 5 * (-1 : ℝ) ^ (n + 1)) / (4 : ℝ) ^ (n + 1) *
        (Nat.fib (k * ((n + 1) / (2 * k))) : ℝ) = 0 :=
  (hasSum_three_sub_five_neg_one_pow_div_four_pow_fib_succ hk).tsum_eq

/-- Scaled-index Lucas parity series at `z = 1 / 4` starting at `n = 0` (`HasSum` form): sums to
`0` for every `1 ≤ k`. -/
theorem hasSum_three_sub_five_neg_one_pow_div_four_pow_lucas {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (3 - 5 * (-1 : ℝ) ^ n) / (4 : ℝ) ^ n *
        (Nat.lucas (k * (n / (2 * k))) : ℝ)) 0 := by
  have hc : φ ^ k * ((1 / 4 : ℝ) ^ (2 * k)) < 1 := by
    have heq : φ ^ k * ((1 / 4 : ℝ) ^ (2 * k)) = (φ / 16) ^ k := by
      rw [pow_mul (1 / 4 : ℝ) 2 k, ← mul_pow]
      congr 1
      ring
    rw [heq]
    have hlt := Real.goldenRatio_lt_two
    exact pow_lt_one₀ (by positivity) (by linarith) (by omega)
  have ha := summable_lucas_mul_pow_of_lt (m := k) (by positivity) hc
  have h := (hasSum_one_sub_sub_one_add_mul_neg_one_pow_div_mul_pow (𝕜 := ℝ)
    (k := 2 * k) (by omega) (even_two_mul k) (z := (1 / 4 : ℝ)) (by norm_num) ha).mul_left 4
  rw [mul_zero] at h
  exact h.congr_fun fun n ↦ by rw [one_div_pow]; ring

/-- Starting at `n = 1` instead of `n = 0` omits `(3 - 5) L_0 = -4`, so the `n ≥ 1` Lucas series
`∑_{n ≥ 1} ((3 - 5 (-1)^n) / 4^n) L_{k ⌊n / (2k)⌋}` evaluates to `4` (`HasSum` form). -/
theorem hasSum_three_sub_five_neg_one_pow_div_four_pow_lucas_succ {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (3 - 5 * (-1 : ℝ) ^ (n + 1)) / (4 : ℝ) ^ (n + 1) *
        (Nat.lucas (k * ((n + 1) / (2 * k))) : ℝ)) 4 := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_three_sub_five_neg_one_pow_div_four_pow_lucas hk)
  simp only [Finset.sum_range_one, pow_zero, mul_one, div_one, Nat.zero_div] at h
  norm_num at h
  exact h

/-- Counterexample witness at `k = 1` for the `n ≥ 1` Lucas series at divisor `4^n`:
the infinite sum equals `4 ≠ 0`. -/
theorem tsum_three_sub_five_neg_one_pow_div_four_pow_lucas_succ_ne_zero :
    (∑' n : ℕ, (3 - 5 * (-1 : ℝ) ^ (n + 1)) / (4 : ℝ) ^ (n + 1) *
        (Nat.lucas (1 * ((n + 1) / (2 * 1))) : ℝ)) ≠ 0 := by
  rw [(hasSum_three_sub_five_neg_one_pow_div_four_pow_lucas_succ (k := 1) le_rfl).tsum_eq]
  norm_num

/-! ### Complex Riemann zeta floor-series representations -/

/-- Complex Riemann zeta floor-series representation (`HasSum` form) for `1 ≤ k` and `2 ≤ m`. -/
theorem hasSum_div_mul_pow_sub_div_pow_mul_riemannZeta {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) :
    HasSum (fun n : ℕ ↦ (((n + 1) / k : ℕ) : ℂ) *
        ((((n + 2 : ℕ) : ℂ) ^ m - ((n + 1 : ℕ) : ℂ) ^ m) /
          (((n + 1 : ℕ) : ℂ) ^ m * ((n + 2 : ℕ) : ℂ) ^ m)))
      (riemannZeta (m : ℂ) / (k : ℂ) ^ m) := by
  have hc := Complex.ofRealCLM.hasSum
    (hasSum_div_mul_pow_sub_div_pow_mul_polylog_one hk hm)
  have hrhs : ((((1 / (k : ℝ) ^ m) * MultipleZeta.polylog m 1 : ℝ) : ℂ)) =
      riemannZeta (m : ℂ) / (k : ℂ) ^ m := by
    rw [Complex.ofReal_mul, MultipleZeta.polylog_one_eq_riemannZeta hm]
    push_cast
    ring
  simp only [Complex.ofRealCLM_apply] at hc
  rw [hrhs] at hc
  exact hc.congr_fun fun n ↦ by
    push_cast
    rfl

/-- Complex Riemann zeta floor-series representation: for `1 ≤ k` and `2 ≤ m`,
`riemannZeta m = k^m ∑' n, ⌊(n + 1) / k⌋ * (((n + 2)^m - (n + 1)^m) / ((n + 1)^m * (n + 2)^m))`. -/
theorem riemannZeta_eq_pow_mul_tsum_div {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) :
    riemannZeta (m : ℂ) =
      (k : ℂ) ^ m * ∑' n : ℕ, (((n + 1) / k : ℕ) : ℂ) *
        ((((n + 2 : ℕ) : ℂ) ^ m - ((n + 1 : ℕ) : ℂ) ^ m) /
          (((n + 1 : ℕ) : ℂ) ^ m * ((n + 2 : ℕ) : ℂ) ^ m)) := by
  rw [(hasSum_div_mul_pow_sub_div_pow_mul_riemannZeta hk hm).tsum_eq]
  have hk_ne : (k : ℂ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))
  field_simp

/-- Complex `riemannZeta 3` form of the harmonic floor-series evaluation at `z = 1 / √2`. -/
theorem riemannZeta_three_eq_harmonic_floor_series :
    riemannZeta 3 =
      (((4 * (2 - √2) *
          (∑' n : ℕ, (harmonic ((n + 1) / 2) : ℝ) /
            ((√2) ^ (n + 1) * ((((n + 1) + 2) / 2 : ℕ) : ℝ) ^ 2)) +
        4 / 3 * (Real.log 2) ^ 3) : ℝ) : ℂ) := by
  have h := MultipleZeta.polylog_one_eq_riemannZeta (k := 3) (by omega)
  rw [Nat.cast_ofNat] at h
  rw [← h, polylog_three_one_eq_harmonic_floor_series]

end Papers.arxiv_2303_15478
