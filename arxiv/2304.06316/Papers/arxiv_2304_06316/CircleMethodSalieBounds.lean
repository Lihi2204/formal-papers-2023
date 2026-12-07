module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
public import Papers.arxiv_2304_06316.CircleMethodDecomposition
public import Papers.arxiv_2304_06316.FareyArcs

import Papers.arxiv_2304_06316.CircleMethodExplicitBounds
import Papers.arxiv_2304_06316.CircleMethodTailBounds
import Papers.arxiv_2304_06316.ParameterBounds
import Papers.arxiv_2304_06316.SalieBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Salié-Sum $O(n^\varepsilon)$ Bounds for Small-Arc and Farey-Tail Circle-Method Errors

This module establishes the divisor-sum $O(n^\varepsilon)$ summation bounds, the abstract
Farey-denominator congruence-interval splitting lemmas for incomplete Salié sums, and the
unconditional $O(n^\varepsilon)$ bounds for the small-arc contour errors (`crankHatS1Err`,
`crankHatS2Err`) and Farey-tail errors (`crankS1Tail`, `crankS2Tail`) for all `1 ≤ k ≤ 12`
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.06316».sum_Icc_gcd_sqrt_mul_rpow_nonneg_le`,
  `Papers.«arxiv-2304.06316».sum_Icc_gcd_sqrt_mul_rpow_half_le`,
  `Papers.«arxiv-2304.06316».sum_Icc_gcd_sqrt_mul_rpow_neg_one_le`
- `Papers.«arxiv-2304.06316».salie_filter_fareyLeft_lt_sum_le`,
  `Papers.«arxiv-2304.06316».salie_filter_fareyLeft_le_sum_le`,
  `Papers.«arxiv-2304.06316».salie_filter_fareyRight_lt_sum_le`,
  `Papers.«arxiv-2304.06316».salie_filter_fareyRight_le_sum_le`,
  `Papers.«arxiv-2304.06316».sum_Ico_tail_len_le`
- `Papers.«arxiv-2304.06316».norm_crankHatS1Err_le_rpow`,
  `Papers.«arxiv-2304.06316».norm_crankHatS2Err_le_rpow`
- `Papers.«arxiv-2304.06316».norm_crankS1Tail_le_rpow`,
  `Papers.«arxiv-2304.06316».norm_crankS2Tail_le_rpow`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - Divisor-sum $O(n^\varepsilon)$ bounds (`L614–623`):
    `sum_Icc_gcd_sqrt_mul_rpow_nonneg_le`, `sum_Icc_gcd_sqrt_mul_rpow_half_le`,
    `sum_Icc_gcd_sqrt_mul_rpow_neg_one_le`.
  - Farey-denominator incomplete Salié interval splitting (`L634–643`, `L658–662`):
    `salie_filter_fareyLeft_lt_sum_le`, `salie_filter_fareyLeft_le_sum_le`,
    `salie_filter_fareyRight_lt_sum_le`, `salie_filter_fareyRight_le_sum_le`,
    `sum_Ico_tail_len_le`.
  - Small-arc $O(n^\varepsilon)$ bounds (`L745`, `L1124–1133`):
    `norm_crankHatS1Err_le_rpow`, `norm_crankHatS2Err_le_rpow`.
  - Farey-tail $O(n^\varepsilon)$ bounds (`L647–665`, `L729–736`, `L1073–1082`):
    `norm_crankS1Tail_le_rpow`, `norm_crankS2Tail_le_rpow`.

## Formalization notes

- Because the Kloosterman-type sums in `crankHatS1Err`, `crankHatS2Err`, `crankS1Tail`, and
  `crankS2Tail` carry phase `-n` rather than `+n`, the true GCD factor from
  `norm_incomplete_dedekindOmega_sum_le` and `norm_incomplete_sumB_kernel_le` is
  `Nat.gcd (24 * n - k) p` rather than `Nat.gcd (24 * n + k) p` (see
  `not_salieSum_literal_add_k` in `SalieBounds`).
- For `k = 1`, `explicitErrT8` and `explicitErrT9` (`O(n^{(4-k)/8})`) do not yield `O(n^ε)`, so
  `norm_crankHatS1Err_le_rpow` and `norm_crankHatS2Err_le_rpow` use the sharpened contour bound
  `norm_chordBesselError_le_rpow_quarter` (`O(n^{-k/4})`).
- For `k = 1` in the Farey tails (`crankS1Tail` and `crankS2Tail`), the source bound
  `Re(1/z) < p` does not hold at all points, and `norm_crankS1Tail_le_rpow` /
  `norm_crankS2Tail_le_rpow` instead use `re_inv_chordZ_le_four_mul` (`Re(1/z) ≤ 4p` for
  `1/(p(N+p)) ≤ |Φ|`), giving `exp(2π + 8π δ) ≤ exp(2π + π/3)`.
-/

public section

namespace Papers.arxiv_2304_06316

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-! ### 1. Divisor-Sum $O(n^\varepsilon)$ Helpers -/

private lemma filter_dvd_Icc_eq_image_mul {d : ℕ} (hd : 0 < d) (N : ℕ) :
    (Finset.Icc 1 N).filter (d ∣ ·) = (Finset.Icc 1 (N / d)).image (d * ·) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hp1, hpN⟩, ⟨q, rfl⟩⟩
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hp1
    exact ⟨q, ⟨hq1, (Nat.le_div_iff_mul_le hd).mpr (mul_comm d q ▸ hpN)⟩, rfl⟩
  · rintro ⟨q, ⟨hq1, hqN⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos hd hq1, mul_comm d q ▸ (Nat.le_div_iff_mul_le hd).mp hqN⟩,
      dvd_mul_right d q⟩

private lemma sum_Icc_gcd_sqrt_mul_le_sum_divisors' {M N : ℕ} (hM : 1 ≤ M) {w : ℕ → ℝ}
    (hw : ∀ p ∈ Finset.Icc 1 N, 0 ≤ w p) :
    ∑ p ∈ Finset.Icc 1 N, Real.sqrt (Nat.gcd M p) * w p ≤
      ∑ d ∈ M.divisors, Real.sqrt (d : ℝ) * ∑ q ∈ Finset.Icc 1 (N / d), w (d * q) := by
  have hM0 : M ≠ 0 := by omega
  have h1 : ∀ p ∈ Finset.Icc 1 N,
      Real.sqrt (Nat.gcd M p) * w p ≤
        ∑ d ∈ M.divisors, (if d ∣ p then Real.sqrt (d : ℝ) * w p else 0) := fun p hp ↦ by
    rw [← Finset.sum_filter]
    refine Finset.single_le_sum (fun d _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hw p hp)) ?_
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_left M p, hM0⟩, Nat.gcd_dvd_right M p⟩
  calc
    ∑ p ∈ Finset.Icc 1 N, Real.sqrt (Nat.gcd M p) * w p
      ≤ ∑ p ∈ Finset.Icc 1 N,
          ∑ d ∈ M.divisors, (if d ∣ p then Real.sqrt (d : ℝ) * w p else 0) :=
        Finset.sum_le_sum h1
    _ = ∑ d ∈ M.divisors,
          ∑ p ∈ Finset.Icc 1 N, (if d ∣ p then Real.sqrt (d : ℝ) * w p else 0) :=
        Finset.sum_comm
    _ = ∑ d ∈ M.divisors, Real.sqrt (d : ℝ) * ∑ q ∈ Finset.Icc 1 (N / d), w (d * q) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        rw [← Finset.sum_filter, ← Finset.mul_sum, filter_dvd_Icc_eq_image_mul hd_pos N,
          Finset.sum_image (fun _ _ _ _ h ↦ mul_right_injective₀ hd_pos.ne' h)]

private lemma sqrt_div_self_le_one {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt (d : ℝ) / (d : ℝ) ≤ 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsq1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := (Real.le_sqrt' (by norm_num)).mpr (by linarith)
  have hle : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by nlinarith [Real.mul_self_sqrt hd_pos.le]
  exact (div_le_one hd_pos).mpr hle

private lemma sum_Icc_rpow_neg_half_le (K : ℕ) :
    ∑ q ∈ Finset.Icc 1 K, (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    set a : ℝ := Real.sqrt (K : ℝ)
    set b : ℝ := Real.sqrt ((K + 1 : ℕ) : ℝ)
    have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hba_sq : b ^ 2 - a ^ 2 = 1 := by
      dsimp only [a, b]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast; ring
    have hrpow : ((K + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / b := by
      dsimp only [b]
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]
    have hstep : 1 / b + 2 * a ≤ 2 * b := by
      rw [← mul_le_mul_iff_right₀ hb_pos, mul_add, mul_div_cancel₀ _ hb_pos.ne']
      have hsq : 0 ≤ (b - a) ^ 2 := sq_nonneg _
      nlinarith
    linarith [ih]

private lemma sum_Icc_gcd_sqrt_mul_rpow_of_divisor_le {M N : ℕ} {ε B : ℝ}
    (hM : 1 ≤ M) (hε : 0 < ε) (hB : 0 ≤ B) {w : ℕ → ℝ}
    (hw : ∀ p ∈ Finset.Icc 1 N, 0 ≤ w p)
    (hterm : ∀ d ∈ M.divisors,
      Real.sqrt (d : ℝ) * ∑ q ∈ Finset.Icc 1 (N / d), w (d * q) ≤ B) :
    ∑ p ∈ Finset.Icc 1 N, Real.sqrt (Nat.gcd M p) * w p ≤
      Nat.divisorRpowBoundConst ε * (M : ℝ) ^ ε * B :=
  calc
    ∑ p ∈ Finset.Icc 1 N, Real.sqrt (Nat.gcd M p) * w p
      ≤ ∑ d ∈ M.divisors, Real.sqrt (d : ℝ) * ∑ q ∈ Finset.Icc 1 (N / d), w (d * q) :=
        sum_Icc_gcd_sqrt_mul_le_sum_divisors' hM hw
    _ ≤ ∑ _d ∈ M.divisors, B := Finset.sum_le_sum hterm
    _ = (M.divisors.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Nat.divisorRpowBoundConst ε * (M : ℝ) ^ ε * B :=
        mul_le_mul_of_nonneg_right (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε M) hB

/-- Divisor-sum $O(M^\varepsilon N^{1 + \varepsilon})$ bound (`main.tex:614–623`): for `M ≥ 1`,
`N ≥ 1`, and `ε > 0`, `∑ p ∈ Icc 1 N, √(gcd M p) * p^ε ≤ C_ε M^ε N^{1 + ε}`. -/
theorem sum_Icc_gcd_sqrt_mul_rpow_nonneg_le {M N : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hε : 0 < ε) :
    ∑ p ∈ Finset.Icc 1 N, Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ ε ≤
      Nat.divisorRpowBoundConst ε * (M : ℝ) ^ ε * (N : ℝ) ^ (1 + ε) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  refine sum_Icc_gcd_sqrt_mul_rpow_of_divisor_le hM hε (by positivity) (fun _ _ ↦ by positivity)
    (B := (N : ℝ) ^ (1 + ε)) fun d hd ↦ ?_
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hq_bd : ∀ q ∈ Finset.Icc 1 (N / d), ((d * q : ℕ) : ℝ) ^ ε ≤ (N : ℝ) ^ ε := fun q hq ↦ by
    have hqN : q ≤ N / d := (Finset.mem_Icc.mp hq).2
    have hdq : d * q ≤ N := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hqN
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdq) hε.le
  have hsum_q : ∑ q ∈ Finset.Icc 1 (N / d), ((d * q : ℕ) : ℝ) ^ ε ≤
      ((N : ℝ) / (d : ℝ)) * (N : ℝ) ^ ε := by
    refine (Finset.sum_le_sum hq_bd).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast (by simpa [mul_comm] using Nat.mul_div_le N d : (N / d) * d ≤ N)
    exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  calc
    Real.sqrt (d : ℝ) * ∑ q ∈ Finset.Icc 1 (N / d), ((d * q : ℕ) : ℝ) ^ ε
      ≤ Real.sqrt (d : ℝ) * (((N : ℝ) / (d : ℝ)) * (N : ℝ) ^ ε) := by gcongr
    _ = (Real.sqrt (d : ℝ) / (d : ℝ)) * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ε) := by
        rw [Real.rpow_one]; ring
    _ = (Real.sqrt (d : ℝ) / (d : ℝ)) * (N : ℝ) ^ (1 + ε) := by rw [← Real.rpow_add hN_pos]
    _ ≤ 1 * (N : ℝ) ^ (1 + ε) :=
        mul_le_mul_of_nonneg_right (sqrt_div_self_le_one hd1) (by positivity)
    _ = (N : ℝ) ^ (1 + ε) := one_mul _

/-- Divisor-sum $O(M^\varepsilon N^{1/2 + \varepsilon})$ bound (`main.tex:614–623`): for `M ≥ 1`,
`N ≥ 1`, and `ε > 0`, `∑ p ∈ Icc 1 N, √(gcd M p) * p^{-1/2 + ε} ≤ 2 C_ε M^ε N^{1/2 + ε}`. -/
theorem sum_Icc_gcd_sqrt_mul_rpow_half_le {M N : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hε : 0 < ε) :
    ∑ p ∈ Finset.Icc 1 N, Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (-(1 / 2 : ℝ) + ε) ≤
      2 * Nat.divisorRpowBoundConst ε * (M : ℝ) ^ ε * (N : ℝ) ^ (1 / 2 + ε) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  refine (sum_Icc_gcd_sqrt_mul_rpow_of_divisor_le hM hε (by positivity) (fun _ _ ↦ by positivity)
    (B := 2 * (N : ℝ) ^ (1 / 2 + ε)) fun d hd ↦ ?_).trans_eq (by ring)
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hq_bd : ∀ q ∈ Finset.Icc 1 (N / d),
      ((d * q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + ε) ≤
        (d : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ ε := fun q hq ↦ by
    rcases Finset.mem_Icc.mp hq with ⟨hq1, hqN⟩
    have hdq_pos : (0 : ℝ) < ((d * q : ℕ) : ℝ) := by
      have : 1 ≤ d * q := Nat.mul_pos hd1 hq1; positivity
    have hdq_le : d * q ≤ N := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hqN
    have hrpow_N : ((d : ℝ) * (q : ℝ)) ^ ε ≤ (N : ℝ) ^ ε :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdq_le) hε.le
    rw [Real.rpow_add hdq_pos, Nat.cast_mul, Real.mul_rpow hd_pos.le (by positivity)]
    exact mul_le_mul_of_nonneg_left hrpow_N (by positivity)
  have hsq_d : Real.sqrt (d : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero]
  have hsum_q :
      ∑ q ∈ Finset.Icc 1 (N / d), ((d * q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + ε) ≤
        (d : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ ε * (2 * Real.sqrt (N : ℝ)) := by
    calc
      ∑ q ∈ Finset.Icc 1 (N / d), ((d * q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + ε)
        ≤ ∑ q ∈ Finset.Icc 1 (N / d),
            (d : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ ε :=
          Finset.sum_le_sum hq_bd
      _ = (d : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ ε *
            ∑ q ∈ Finset.Icc 1 (N / d), (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
      _ ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ ε * (2 * Real.sqrt ((N / d : ℕ) : ℝ)) := by
          gcongr; exact sum_Icc_rpow_neg_half_le (N / d)
      _ ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ ε * (2 * Real.sqrt (N : ℝ)) := by
          gcongr; exact_mod_cast Nat.div_le_self N d
  calc
    Real.sqrt (d : ℝ) * ∑ q ∈ Finset.Icc 1 (N / d), ((d * q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + ε)
      ≤ Real.sqrt (d : ℝ) * ((d : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ ε *
          (2 * Real.sqrt (N : ℝ))) := by gcongr
    _ = (Real.sqrt (d : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ))) *
          (2 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ ε)) := by simp_rw [Real.sqrt_eq_rpow]; ring
    _ = 2 * (N : ℝ) ^ (1 / 2 + ε) := by rw [hsq_d, one_mul, ← Real.rpow_add hN_pos]

/-- Divisor-sum $O((\log N) M^\varepsilon N^\varepsilon)$ bound (`main.tex:614–623`): for `M ≥ 1`,
`N ≥ 1`, and `ε > 0`, `∑ p ∈ Icc 1 N, √(gcd M p) * p^{-1 + ε} ≤ (1 + log N) C_ε M^ε N^ε`. -/
theorem sum_Icc_gcd_sqrt_mul_rpow_neg_one_le {M N : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hε : 0 < ε) :
    ∑ p ∈ Finset.Icc 1 N, Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (-1 + ε) ≤
      (1 + Real.log (N : ℝ)) * Nat.divisorRpowBoundConst ε * (M : ℝ) ^ ε * (N : ℝ) ^ ε := by
  have hlog_nn : 0 ≤ 1 + Real.log (N : ℝ) := by linarith [Real.log_natCast_nonneg N]
  refine (sum_Icc_gcd_sqrt_mul_rpow_of_divisor_le hM hε (by positivity) (fun _ _ ↦ by positivity)
    (B := (1 + Real.log (N : ℝ)) * (N : ℝ) ^ ε) fun d hd ↦ ?_).trans_eq (by ring)
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  have hq_bd : ∀ q ∈ Finset.Icc 1 (N / d),
      ((d * q : ℕ) : ℝ) ^ (-1 + ε) ≤ (d : ℝ)⁻¹ * (q : ℝ)⁻¹ * (N : ℝ) ^ ε := fun q hq ↦ by
    rcases Finset.mem_Icc.mp hq with ⟨hq1, hqN⟩
    have hdq_pos : (0 : ℝ) < ((d * q : ℕ) : ℝ) := by
      have : 1 ≤ d * q := Nat.mul_pos hd1 hq1; positivity
    have hdq_le : d * q ≤ N := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hqN
    have hrpow_N : ((d : ℝ) * (q : ℝ)) ^ ε ≤ (N : ℝ) ^ ε :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdq_le) hε.le
    rw [Real.rpow_add hdq_pos, Real.rpow_neg_one, Nat.cast_mul, mul_inv]
    exact mul_le_mul_of_nonneg_left hrpow_N (by positivity)
  have hinv_le : ∑ q ∈ Finset.Icc 1 (N / d), (q : ℝ)⁻¹ ≤ 1 + Real.log (N : ℝ) := by
    calc
      ∑ q ∈ Finset.Icc 1 (N / d), (q : ℝ)⁻¹
        ≤ ∑ q ∈ Finset.Icc 1 N, (q : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (Nat.div_le_self N d)) (fun _ _ _ ↦ by positivity)
      _ ≤ Real.log (N : ℝ) + 1 := Nat.sum_Icc_inv_le_log_add_one hN
      _ = 1 + Real.log (N : ℝ) := add_comm _ _
  have hsum_q :
      ∑ q ∈ Finset.Icc 1 (N / d), ((d * q : ℕ) : ℝ) ^ (-1 + ε) ≤
        (d : ℝ)⁻¹ * (N : ℝ) ^ ε * (1 + Real.log (N : ℝ)) := by
    calc
      ∑ q ∈ Finset.Icc 1 (N / d), ((d * q : ℕ) : ℝ) ^ (-1 + ε)
        ≤ ∑ q ∈ Finset.Icc 1 (N / d), (d : ℝ)⁻¹ * (q : ℝ)⁻¹ * (N : ℝ) ^ ε :=
          Finset.sum_le_sum hq_bd
      _ = (d : ℝ)⁻¹ * (N : ℝ) ^ ε * ∑ q ∈ Finset.Icc 1 (N / d), (q : ℝ)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
      _ ≤ (d : ℝ)⁻¹ * (N : ℝ) ^ ε * (1 + Real.log (N : ℝ)) := by gcongr
  calc
    Real.sqrt (d : ℝ) * ∑ q ∈ Finset.Icc 1 (N / d), ((d * q : ℕ) : ℝ) ^ (-1 + ε)
      ≤ Real.sqrt (d : ℝ) * ((d : ℝ)⁻¹ * (N : ℝ) ^ ε * (1 + Real.log (N : ℝ))) := by gcongr
    _ = (Real.sqrt (d : ℝ) / (d : ℝ)) * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ ε) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ 1 * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_right (sqrt_div_self_le_one hd1) (by positivity)
    _ = (1 + Real.log (N : ℝ)) * (N : ℝ) ^ ε := one_mul _

/-! ### 2. Abstract Farey-Denominator Salié Interval Helpers -/

private def denomGen (D h : ℤ) (p N : ℕ) : ℕ :=
  N - (((N : ℤ) - D * modNegInv h p) % (p : ℤ)).toNat

private lemma denomGen_neg_one_eq_fareyLeft (h : ℤ) (p N : ℕ) :
    denomGen (-1) h p N = fareyLeftDenom h p N := by
  rw [denomGen, fareyLeftDenom_def, neg_one_mul, sub_neg_eq_add]

private lemma denomGen_one_eq_fareyRight (h : ℤ) (p N : ℕ) :
    denomGen 1 h p N = fareyRightDenom h p N := by
  rw [denomGen, fareyRightDenom_def, one_mul]

private lemma denomGen_add_split {D : ℤ} {p N : ℕ} (hp : 1 ≤ p) (h : ℤ) :
    ((D * modNegInv h p) % (p : ℤ) ≤ (N : ℤ) % (p : ℤ) →
      (denomGen D h p N + p : ℤ) =
        (p : ℤ) * ((N : ℤ) / (p : ℤ) + 1) + (D * modNegInv h p) % (p : ℤ)) ∧
    ((N : ℤ) % (p : ℤ) < (D * modNegInv h p) % (p : ℤ) →
      (1 ≤ (N : ℤ) / (p : ℤ) →
        (denomGen D h p N + p : ℤ) =
          (p : ℤ) * ((N : ℤ) / (p : ℤ)) + (D * modNegInv h p) % (p : ℤ)) ∧
      ((N : ℤ) / (p : ℤ) = 0 → denomGen D h p N + p = p)) := by
  set r : ℤ := (D * modNegInv h p) % (p : ℤ)
  set N₀ : ℤ := (N : ℤ) % (p : ℤ)
  set q : ℤ := (N : ℤ) / (p : ℤ)
  have hpZ : (0 : ℤ) < (p : ℤ) := by omega
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hpZ.ne'
  have hrp : r < (p : ℤ) := Int.emod_lt_of_pos _ hpZ
  have hN0 : 0 ≤ N₀ := Int.emod_nonneg _ hpZ.ne'
  have hNp : N₀ < (p : ℤ) := Int.emod_lt_of_pos _ hpZ
  have hN_eq : (N : ℤ) = (p : ℤ) * q + N₀ := (Int.mul_ediv_add_emod (N : ℤ) (p : ℤ)).symm
  have hq0 : 0 ≤ q := Int.ediv_nonneg (Nat.cast_nonneg N) hpZ.le
  have hmod_base : (N : ℤ) - D * modNegInv h p ≡ N₀ - r [ZMOD (p : ℤ)] :=
    (Int.mod_modEq (N : ℤ) (p : ℤ)).symm.sub
      (Int.mod_modEq (D * modNegInv h p) (p : ℤ)).symm
  refine ⟨fun hrN ↦ ?_, fun hrN ↦ ⟨fun hq1 ↦ ?_, fun hq_eq ↦ ?_⟩⟩
  · have hrem : ((N : ℤ) - D * modNegInv h p) % (p : ℤ) = N₀ - r := by
      rw [Int.ModEq] at hmod_base
      rw [hmod_base, Int.emod_eq_of_lt (by omega) (by omega)]
    have hle : (N₀ - r).toNat ≤ N := by
      have : 0 ≤ (p : ℤ) * q := mul_nonneg hpZ.le hq0
      omega
    rw [denomGen, hrem, Int.ofNat_sub hle, Int.toNat_of_nonneg (by omega)]
    linarith
  · have hmod' : (N : ℤ) - D * modNegInv h p ≡ N₀ - r + (p : ℤ) [ZMOD (p : ℤ)] :=
      hmod_base.trans (by rw [Int.ModEq, Int.add_emod_right])
    have hrem : ((N : ℤ) - D * modNegInv h p) % (p : ℤ) = N₀ - r + (p : ℤ) := by
      rw [Int.ModEq] at hmod'
      rw [hmod', Int.emod_eq_of_lt (by omega) (by omega)]
    have hpq : (p : ℤ) ≤ (p : ℤ) * q := le_mul_of_one_le_right hpZ.le hq1
    have hle : (N₀ - r + (p : ℤ)).toNat ≤ N := by omega
    rw [denomGen, hrem, Int.ofNat_sub hle, Int.toNat_of_nonneg (by omega)]
    linarith
  · have hmod' : (N : ℤ) - D * modNegInv h p ≡ N₀ - r + (p : ℤ) [ZMOD (p : ℤ)] :=
      hmod_base.trans (by rw [Int.ModEq, Int.add_emod_right])
    have hrem : ((N : ℤ) - D * modNegInv h p) % (p : ℤ) = N₀ - r + (p : ℤ) := by
      rw [Int.ModEq] at hmod'
      rw [hmod', Int.emod_eq_of_lt (by omega) (by omega)]
    have hN_small : (N : ℤ) = N₀ := by rw [hN_eq, hq_eq, mul_zero, zero_add]
    have hle : N ≤ (N₀ - r + (p : ℤ)).toNat := by omega
    rw [denomGen, hrem, Nat.sub_eq_zero_of_le hle, zero_add]

private lemma salie_filter_denomGen_sum_le (isLe : Bool) (D : ℤ) {p N ℓ : ℕ}
    {f : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ σ₁ σ₂ : ℤ,
      ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
          σ₁ ≤ (D * modNegInv (h : ℤ) p) % (p : ℤ) ∧
            (D * modNegInv (h : ℤ) p) % (p : ℤ) ≤ σ₂), f h‖ ≤ B) :
    ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
        if isLe then denomGen D (h : ℤ) p N + p ≤ ℓ
        else ℓ < denomGen D (h : ℤ) p N + p), f h‖ ≤ 2 * B := by
  by_cases hp0 : p = 0
  · subst hp0
    have hcop : coprimeResidues 0 = ∅ := by simp [coprimeResidues_def]
    simp [hcop]; linarith
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
  have hpZ : (0 : ℤ) < (p : ℤ) := by omega
  set N₀ : ℤ := (N : ℤ) % (p : ℤ)
  set q : ℤ := (N : ℤ) / (p : ℤ)
  let r : ℕ → ℤ := fun h ↦ (D * modNegInv (h : ℤ) p) % (p : ℤ)
  let Q : ℕ → Prop := fun h ↦
    if isLe then denomGen D (h : ℤ) p N + p ≤ ℓ else ℓ < denomGen D (h : ℤ) p N + p
  have hr_bounds : ∀ h : ℕ, 0 ≤ r h ∧ r h < (p : ℤ) := fun h ↦
    ⟨Int.emod_nonneg _ hpZ.ne', Int.emod_lt_of_pos _ hpZ⟩
  have hpart : (coprimeResidues p).filter Q =
      (coprimeResidues p).filter (fun h ↦ r h ≤ N₀ ∧ Q h) ∪
        (coprimeResidues p).filter (fun h ↦ N₀ < r h ∧ Q h) := by
    ext h; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hh, hQ⟩ ↦ (le_or_gt (r h) N₀).elim (fun h1 ↦ Or.inl ⟨hh, h1, hQ⟩)
      (fun h2 ↦ Or.inr ⟨hh, h2, hQ⟩), by rintro (⟨hh, _, hQ⟩ | ⟨hh, _, hQ⟩) <;> exact ⟨hh, hQ⟩⟩
  have hdisj : Disjoint ((coprimeResidues p).filter (fun h ↦ r h ≤ N₀ ∧ Q h))
      ((coprimeResidues p).filter (fun h ↦ N₀ < r h ∧ Q h)) := by
    rw [Finset.disjoint_filter]; intro h _ h1 h2; omega
  have htri : ‖∑ h ∈ (coprimeResidues p).filter Q, f h‖ ≤
      ‖∑ h ∈ (coprimeResidues p).filter (fun h ↦ r h ≤ N₀ ∧ Q h), f h‖ +
        ‖∑ h ∈ (coprimeResidues p).filter (fun h ↦ N₀ < r h ∧ Q h), f h‖ := by
    rw [hpart, Finset.sum_union hdisj]; exact norm_add_le _ _
  have hbound1 : ‖∑ h ∈ (coprimeResidues p).filter (fun h ↦ r h ≤ N₀ ∧ Q h), f h‖ ≤ B := by
    let σ₁ : ℤ := if isLe then 0 else max 0 ((ℓ : ℤ) + 1 - (p : ℤ) * (q + 1))
    let σ₂ : ℤ := if isLe then min N₀ ((ℓ : ℤ) - (p : ℤ) * (q + 1)) else N₀
    have heq : (coprimeResidues p).filter (fun h ↦ r h ≤ N₀ ∧ Q h) =
        (coprimeResidues p).filter (fun h ↦ σ₁ ≤ r h ∧ r h ≤ σ₂) := by
      ext h; simp only [Finset.mem_filter, Q, σ₁, σ₂]; refine and_congr_right fun _ ↦ ?_
      have ⟨hr0, _⟩ := hr_bounds h
      have hsplit : r h ≤ N₀ → (denomGen D (h : ℤ) p N + p : ℤ) = (p : ℤ) * (q + 1) + r h :=
        (denomGen_add_split (D := D) (N := N) hp1 (h : ℤ)).1
      cases isLe <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · constructor <;> rintro ⟨h1, h2⟩
        · have hd := hsplit h1; exact ⟨max_le hr0 (by omega), h1⟩
        · have hd := hsplit h2
          have := (le_max_right (0 : ℤ) ((ℓ : ℤ) + 1 - (p : ℤ) * (q + 1))).trans h1
          exact ⟨h2, by omega⟩
      · constructor <;> rintro ⟨h1, h2⟩
        · have hd := hsplit h1; exact ⟨hr0, le_min h1 (by omega)⟩
        · have hrN : r h ≤ N₀ := h2.trans (min_le_left _ _)
          have hd := hsplit hrN
          have := h2.trans (min_le_right _ _)
          exact ⟨hrN, by omega⟩
    rw [heq]; exact hbound σ₁ σ₂
  have hbound2 : ‖∑ h ∈ (coprimeResidues p).filter (fun h ↦ N₀ < r h ∧ Q h), f h‖ ≤ B := by
    have hq0 : 0 ≤ q := Int.ediv_nonneg (Nat.cast_nonneg N) hpZ.le
    by_cases hq1 : 1 ≤ q
    · let σ₁ : ℤ := if isLe then N₀ + 1 else max (N₀ + 1) ((ℓ : ℤ) + 1 - (p : ℤ) * q)
      let σ₂ : ℤ := if isLe then min ((p : ℤ) - 1) ((ℓ : ℤ) - (p : ℤ) * q) else (p : ℤ) - 1
      have heq : (coprimeResidues p).filter (fun h ↦ N₀ < r h ∧ Q h) =
          (coprimeResidues p).filter (fun h ↦ σ₁ ≤ r h ∧ r h ≤ σ₂) := by
        ext h; simp only [Finset.mem_filter, Q, σ₁, σ₂]; refine and_congr_right fun _ ↦ ?_
        have ⟨_, hrp⟩ := hr_bounds h
        have hsplit : N₀ < r h → (denomGen D (h : ℤ) p N + p : ℤ) = (p : ℤ) * q + r h :=
          fun hrN ↦ ((denomGen_add_split (D := D) (N := N) hp1 (h : ℤ)).2 hrN).1 hq1
        cases isLe <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · constructor <;> rintro ⟨h1, h2⟩
          · have hd := hsplit h1; exact ⟨max_le (by omega) (by omega), by omega⟩
          · have hrN : N₀ < r h := by
              have := (le_max_left (N₀ + 1) ((ℓ : ℤ) + 1 - (p : ℤ) * q)).trans h1; omega
            have hd := hsplit hrN
            have := (le_max_right (N₀ + 1) ((ℓ : ℤ) + 1 - (p : ℤ) * q)).trans h1
            exact ⟨hrN, by omega⟩
        · constructor <;> rintro ⟨h1, h2⟩
          · have hd := hsplit h1; exact ⟨by omega, le_min (by omega) (by omega)⟩
          · have hrN : N₀ < r h := by omega
            have hd := hsplit hrN
            have := h2.trans (min_le_right _ _)
            exact ⟨hrN, by omega⟩
      rw [heq]; exact hbound σ₁ σ₂
    · have hq_eq : q = 0 := by omega
      let cond : Prop := if isLe then p ≤ ℓ else ℓ < p
      by_cases hcond : cond
      · have heq : (coprimeResidues p).filter (fun h ↦ N₀ < r h ∧ Q h) =
            (coprimeResidues p).filter (fun h ↦ N₀ + 1 ≤ r h ∧ r h ≤ (p : ℤ) - 1) := by
          ext h; simp only [Finset.mem_filter, Q]; refine and_congr_right fun _ ↦ ?_
          have ⟨_, hrp⟩ := hr_bounds h
          have hsplit : N₀ < r h → denomGen D (h : ℤ) p N + p = p :=
            fun hrN ↦ ((denomGen_add_split (D := D) (N := N) hp1 (h : ℤ)).2 hrN).2 hq_eq
          cases isLe <;> simp only [Bool.false_eq_true, ↓reduceIte, cond] at hcond ⊢
          · exact ⟨fun ⟨h1, _⟩ ↦ by omega, fun ⟨h1, _⟩ ↦
              ⟨by omega, by rw [hsplit (by omega)]; exact hcond⟩⟩
          · exact ⟨fun ⟨h1, _⟩ ↦ by omega, fun ⟨h1, _⟩ ↦
              ⟨by omega, by rw [hsplit (by omega)]; exact hcond⟩⟩
        rw [heq]; exact hbound (N₀ + 1) ((p : ℤ) - 1)
      · have heq : (coprimeResidues p).filter (fun h ↦ N₀ < r h ∧ Q h) = ∅ := by
          ext h; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, Q]
          intro _ hrN hQ
          have hsplit := ((denomGen_add_split (D := D) (N := N) hp1 (h : ℤ)).2 hrN).2 hq_eq
          cases isLe <;> simp only [Bool.false_eq_true, ↓reduceIte, cond] at hcond hQ
          · rw [hsplit] at hQ; exact hcond hQ
          · rw [hsplit] at hQ; exact hcond hQ
        rw [heq, Finset.sum_empty, norm_zero]; exact hB
  exact htri.trans (by linarith)

/-- Incomplete Salié sum bound filtered by `ℓ < fareyLeftDenom h p N + p` (`main.tex:658–662`),
splitting into at most two congruence intervals for `(-modNegInv h p) % p`. -/
theorem salie_filter_fareyLeft_lt_sum_le {p N ℓ : ℕ} {f : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ σ₁ σ₂ : ℤ,
      ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
          σ₁ ≤ ((-1 : ℤ) * modNegInv (h : ℤ) p) % (p : ℤ) ∧
            ((-1 : ℤ) * modNegInv (h : ℤ) p) % (p : ℤ) ≤ σ₂), f h‖ ≤ B) :
    ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
        ℓ < fareyLeftDenom (h : ℤ) p N + p), f h‖ ≤ 2 * B := by
  have h := salie_filter_denomGen_sum_le false (-1) (N := N) (ℓ := ℓ) hB hbound
  simpa only [Bool.false_eq_true, ↓reduceIte, denomGen_neg_one_eq_fareyLeft] using h

/-- Incomplete Salié sum bound filtered by `fareyLeftDenom h p N + p ≤ ℓ` (`main.tex:634–643`),
splitting into at most two congruence intervals for `(-modNegInv h p) % p`. -/
theorem salie_filter_fareyLeft_le_sum_le {p N ℓ : ℕ} {f : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ σ₁ σ₂ : ℤ,
      ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
          σ₁ ≤ ((-1 : ℤ) * modNegInv (h : ℤ) p) % (p : ℤ) ∧
            ((-1 : ℤ) * modNegInv (h : ℤ) p) % (p : ℤ) ≤ σ₂), f h‖ ≤ B) :
    ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
        fareyLeftDenom (h : ℤ) p N + p ≤ ℓ), f h‖ ≤ 2 * B := by
  have h := salie_filter_denomGen_sum_le true (-1) (N := N) (ℓ := ℓ) hB hbound
  simpa only [↓reduceIte, denomGen_neg_one_eq_fareyLeft] using h

/-- Incomplete Salié sum bound filtered by `ℓ < fareyRightDenom h p N + p` (`main.tex:658–662`),
splitting into at most two congruence intervals for `(modNegInv h p) % p`. -/
theorem salie_filter_fareyRight_lt_sum_le {p N ℓ : ℕ} {f : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ σ₁ σ₂ : ℤ,
      ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
          σ₁ ≤ ((1 : ℤ) * modNegInv (h : ℤ) p) % (p : ℤ) ∧
            ((1 : ℤ) * modNegInv (h : ℤ) p) % (p : ℤ) ≤ σ₂), f h‖ ≤ B) :
    ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
        ℓ < fareyRightDenom (h : ℤ) p N + p), f h‖ ≤ 2 * B := by
  have h := salie_filter_denomGen_sum_le false 1 (N := N) (ℓ := ℓ) hB hbound
  simpa only [Bool.false_eq_true, ↓reduceIte, denomGen_one_eq_fareyRight] using h

/-- Incomplete Salié sum bound filtered by `fareyRightDenom h p N + p ≤ ℓ` (`main.tex:634–643`),
splitting into at most two congruence intervals for `(modNegInv h p) % p`. -/
theorem salie_filter_fareyRight_le_sum_le {p N ℓ : ℕ} {f : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ σ₁ σ₂ : ℤ,
      ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
          σ₁ ≤ ((1 : ℤ) * modNegInv (h : ℤ) p) % (p : ℤ) ∧
            ((1 : ℤ) * modNegInv (h : ℤ) p) % (p : ℤ) ≤ σ₂), f h‖ ≤ B) :
    ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
        fareyRightDenom (h : ℤ) p N + p ≤ ℓ), f h‖ ≤ 2 * B := by
  have h := salie_filter_denomGen_sum_le true 1 (N := N) (ℓ := ℓ) hB hbound
  simpa only [↓reduceIte, denomGen_one_eq_fareyRight] using h

/-- Telescoping Farey-tail interval-length sum bound (`main.tex:643`):
for `n ≥ 1` and `p ≥ 1`, `∑ ℓ ∈ Finset.Ico N (N + p), (1/(p ℓ) - 1/(p(ℓ + 1))) ≤ 4 / n`. -/
theorem sum_Ico_tail_len_le {p n : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    ∑ ℓ ∈ Finset.Ico (Nat.sqrt n) (Nat.sqrt n + p),
        (1 / ((p : ℝ) * (ℓ : ℝ)) - 1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ))) ≤
      4 / (n : ℝ) := by
  set N : ℕ := Nat.sqrt n
  have hN1 : 1 ≤ N := Nat.sqrt_pos.mpr hn
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have htele : ∀ m : ℕ,
      ∑ ℓ ∈ Finset.Ico N (N + m),
          (1 / ((p : ℝ) * (ℓ : ℝ)) - 1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ))) =
        1 / ((p : ℝ) * (N : ℝ)) - 1 / ((p : ℝ) * ((N + m : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show N + (m + 1) = (N + m) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : N ≤ N + m), ih]
      push_cast
      ring
  rw [htele p]
  have hsub_eq : 1 / ((p : ℝ) * (N : ℝ)) - 1 / ((p : ℝ) * ((N + p : ℕ) : ℝ)) =
      1 / ((N : ℝ) * ((N : ℝ) + (p : ℝ))) := by
    push_cast
    field_simp [hp_pos.ne', hN_pos.ne']
    ring
  have hn_lt : n < (N + 1) ^ 2 := by simpa [Nat.succ_eq_add_one, sq] using Nat.lt_succ_sqrt n
  have hn_le_four : (n : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by
    have h4 : (N + 1) ^ 2 ≤ 4 * N ^ 2 := by nlinarith
    exact_mod_cast hn_lt.le.trans h4
  calc
    1 / ((p : ℝ) * (N : ℝ)) - 1 / ((p : ℝ) * ((N + p : ℕ) : ℝ))
      = 1 / ((N : ℝ) * ((N : ℝ) + (p : ℝ))) := hsub_eq
    _ ≤ 1 / (N : ℝ) ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hN_pos) (by nlinarith)
    _ ≤ 4 / (n : ℝ) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hN_pos) hn_pos, one_mul]
        exact hn_le_four

/-! ### 3. Shared Power-Algebra and Salié-Kernel Helpers -/

private lemma rpow_M_mul_N_le {k n : ℕ} (hk12 : k ≤ 12) (hn : 1 ≤ n) {ε a : ℝ}
    (hε : 0 < ε) (ha : 0 ≤ a) :
    let M : ℕ := (24 * (n : ℤ) - (k : ℤ)).natAbs
    (n : ℝ) ^ (-(a / 2)) * (M : ℝ) ^ (ε / 2) * (Nat.sqrt n : ℝ) ^ (a + ε / 2) ≤
      (24 : ℝ) ^ (ε / 2) * (n : ℝ) ^ ε := by
  intro M
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hM_le : M ≤ 24 * n := by dsimp only [M]; omega
  have hM_rpow : (M : ℝ) ^ (ε / 2) ≤ (24 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    have h1 : (M : ℝ) ≤ 24 * (n : ℝ) := by exact_mod_cast hM_le
    calc
      (M : ℝ) ^ (ε / 2) ≤ (24 * (n : ℝ)) ^ (ε / 2) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = (24 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := Real.mul_rpow (by norm_num) hn_pos.le
  have hN_le : (Nat.sqrt n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : Nat.sqrt n ^ 2 ≤ n)
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le hsq
  have hN_rpow : (Nat.sqrt n : ℝ) ^ (a + ε / 2) ≤ (n : ℝ) ^ (a / 2 + ε / 4) := by
    calc
      (Nat.sqrt n : ℝ) ^ (a + ε / 2)
        ≤ ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (a + ε / 2) :=
          Real.rpow_le_rpow (by positivity) hN_le (by positivity)
      _ = (n : ℝ) ^ (a / 2 + ε / 4) := by rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
  calc
    (n : ℝ) ^ (-(a / 2)) * (M : ℝ) ^ (ε / 2) * (Nat.sqrt n : ℝ) ^ (a + ε / 2)
      ≤ (n : ℝ) ^ (-(a / 2)) * ((24 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) *
          (n : ℝ) ^ (a / 2 + ε / 4) := by gcongr
    _ = (24 : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (-(a / 2)) * (n : ℝ) ^ (ε / 2) *
          (n : ℝ) ^ (a / 2 + ε / 4)) := by ring
    _ = (24 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (3 * ε / 4) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 2; ring
    _ ≤ (24 : ℝ) ^ (ε / 2) * (n : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
          (by positivity)

private lemma natAbs_twentyFour_mul_sub_pos {n k : ℕ} (hn : 1 ≤ n) (hk12 : k ≤ 12) :
    1 ≤ (24 * (n : ℤ) - (k : ℤ)).natAbs := by
  omega

private lemma filter_modNegInv_full_eq {p : ℕ} (hp : 1 ≤ p) (D : ℤ) :
    (coprimeResidues p).filter (fun h : ℕ ↦
        (0 : ℤ) ≤ (D * modNegInv (h : ℤ) p) % (p : ℤ) ∧
          (D * modNegInv (h : ℤ) p) % (p : ℤ) ≤ (p : ℤ) - 1) =
      coprimeResidues p := by
  have hpZ : (0 : ℤ) < (p : ℤ) := by omega
  exact Finset.filter_true_of_mem fun h _ ↦
    ⟨Int.emod_nonneg _ hpZ.ne', by have := Int.emod_lt_of_pos (D * modNegInv (h : ℤ) p) hpZ; omega⟩

private lemma norm_sum_filter_sigmaOnePrefactor_le {C₂ ε : ℝ} {c : ℕ}
    (hsalie : ∀ (k : ℕ) (a n m : ℤ) (p : ℕ), 1 ≤ p → c ∣ p → ∀ (D σ₁ σ₂ : ℤ),
      ‖(-1 : ℂ) ^ (a * (p : ℤ) + 1) * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
          ∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
              σ₁ ≤ (D * modNegInv (h : ℤ) p) % (p : ℤ) ∧
                (D * modNegInv (h : ℤ) p) % (p : ℤ) ≤ σ₂),
            (dedekindOmega (h : ℤ) p ^ k /
                (Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ)) : ℂ)) *
              Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
                (modNegInv (h : ℤ) p : ℂ) / (c : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ ≤
        C₂ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε))
    {k a p n : ℕ} (hp1 : 1 ≤ p) (hcp : c ∣ p) (D σ₁ σ₂ : ℤ) :
    ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
        σ₁ ≤ (D * modNegInv (h : ℤ) p) % (p : ℤ) ∧
          (D * modNegInv (h : ℤ) p) % (p : ℤ) ≤ σ₂),
        sigmaOnePrefactor k a c p h n‖ ≤
      C₂ * Real.sqrt (Nat.gcd (24 * (n : ℤ) - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε) := by
  let S := (coprimeResidues p).filter (fun h : ℕ ↦
    σ₁ ≤ (D * modNegInv (h : ℤ) p) % (p : ℤ) ∧ (D * modNegInv (h : ℤ) p) % (p : ℤ) ≤ σ₂)
  have hrew : ∑ h ∈ S, sigmaOnePrefactor k a c p h n =
      Complex.I * ((-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + 1) *
        (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
        ∑ h ∈ S,
          (dedekindOmega (h : ℤ) p ^ k /
              (Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ)) : ℂ)) *
            Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
              (modNegInv (h : ℤ) p : ℂ) / (c : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              ((-(n : ℤ) : ℂ) * (h : ℂ) + ((0 : ℤ) : ℂ) * (modNegInv (h : ℤ) p : ℂ)))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [sigmaOnePrefactor_def]
    simp only [Int.cast_natCast, Int.cast_zero, zero_mul, add_zero]
    ring
  rw [hrew, norm_mul, Complex.norm_I, one_mul]
  exact hsalie k (a : ℤ) (n : ℤ) 0 p hp1 hcp D σ₁ σ₂

private lemma norm_sum_filter_sigmaTwoBranchKernel_le {C₁ ε : ℝ}
    (hsalie : ∀ (k : ℕ) (n m : ℤ) (p : ℕ), 1 ≤ p → ∀ (D σ₁ σ₂ : ℤ),
      ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
          σ₁ ≤ (D * modNegInv (h : ℤ) p) % (p : ℤ) ∧
            (D * modNegInv (h : ℤ) p) % (p : ℤ) ≤ σ₂),
          dedekindOmega (h : ℤ) p ^ k *
            Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ ≤
        C₁ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε))
    {k a c p n : ℕ} (hp1 : 1 ≤ p) (m D σ₁ σ₂ : ℤ) :
    ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
        σ₁ ≤ (D * modNegInv (h : ℤ) p) % (p : ℤ) ∧
          (D * modNegInv (h : ℤ) p) % (p : ℤ) ≤ σ₂),
        sigmaTwoBranchKernel k a c p h n m‖ ≤
      2 * C₁ * Real.sqrt (Nat.gcd (24 * (n : ℤ) - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε) := by
  let S := (coprimeResidues p).filter (fun h : ℕ ↦
    σ₁ ≤ (D * modNegInv (h : ℤ) p) % (p : ℤ) ∧ (D * modNegInv (h : ℤ) p) % (p : ℤ) ≤ σ₂)
  have hrew : ∑ h ∈ S, sigmaTwoBranchKernel k a c p h n m =
      (2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
        (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + paramL (a : ℤ) p c)) *
        ∑ h ∈ S, dedekindOmega (h : ℤ) p ^ k *
          Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
            ((-(n : ℤ) : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [sigmaTwoBranchKernel_def]
    simp only [Int.cast_natCast]
    ring
  have hpre : ‖2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
      (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + paramL (a : ℤ) p c)‖ ≤ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      norm_zpow, norm_neg, norm_one, one_zpow, mul_one]
    linarith [Real.abs_sin_le_one (Real.pi * (a : ℝ) / (c : ℝ))]
  rw [hrew, norm_mul]
  exact (mul_le_mul hpre (hsalie k (n : ℤ) m p hp1 D σ₁ σ₂) (norm_nonneg _) zero_le_two).trans_eq
    (by ring)

private noncomputable def besBoundConst (k : ℕ) : ℝ :=
  2 * Real.exp (2 * Real.pi + 2 * Real.pi * ((k : ℝ) / 24)) *
    ((2 : ℝ) ^ (3 / 2 : ℝ) / ((k : ℝ) + 2) + 2 / (k : ℝ)) * (5 : ℝ) ^ ((k : ℝ) / 4)

private lemma besBoundConst_pos {k : ℕ} (hk1 : 1 ≤ k) : 0 < besBoundConst k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  dsimp only [besBoundConst]; positivity

private lemma rpow_quarter_divisor_finish {k n : ℕ} {ε A X : ℝ}
    (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hn : 1 ≤ n) (hε : 0 < ε) (hA : 0 ≤ A)
    (hX : X ≤ A * (n : ℝ) ^ (-(k : ℝ) / 4) *
      ∑ p ∈ Finset.Icc 1 (Nat.sqrt n),
        Real.sqrt (Nat.gcd (24 * (n : ℤ) - (k : ℤ)).natAbs p) *
          (p : ℝ) ^ (-(1 / 2 : ℝ) + ε / 2)) :
    X ≤ A * (2 * Nat.divisorRpowBoundConst (ε / 2) * (24 : ℝ) ^ (ε / 2)) * (n : ℝ) ^ ε := by
  set N : ℕ := Nat.sqrt n
  set M : ℕ := (24 * (n : ℤ) - (k : ℤ)).natAbs
  have hN1 : 1 ≤ N := Nat.sqrt_pos.mpr hn
  have hM1 : 1 ≤ M := natAbs_twentyFour_mul_sub_pos hn hk12
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdiv_sum := sum_Icc_gcd_sqrt_mul_rpow_half_le hM1 hN1 (half_pos hε)
  have hnk_le : (n : ℝ) ^ (-(k : ℝ) / 4) ≤ (n : ℝ) ^ (-((1 / 2 : ℝ) / 2)) := by
    refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  have hrpow := rpow_M_mul_N_le hk12 hn hε (a := 1 / 2) (by norm_num)
  have hdiv_nn : 0 ≤ Nat.divisorRpowBoundConst (ε / 2) :=
    (Nat.divisorRpowBoundConst_pos (half_pos hε)).le
  calc
    X ≤ A * (n : ℝ) ^ (-(k : ℝ) / 4) *
          (2 * Nat.divisorRpowBoundConst (ε / 2) * (M : ℝ) ^ (ε / 2) *
            (N : ℝ) ^ (1 / 2 + ε / 2)) :=
        hX.trans (mul_le_mul_of_nonneg_left hdiv_sum (by positivity))
    _ ≤ A * (n : ℝ) ^ (-((1 / 2 : ℝ) / 2)) *
          (2 * Nat.divisorRpowBoundConst (ε / 2) * (M : ℝ) ^ (ε / 2) *
            (N : ℝ) ^ (1 / 2 + ε / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnk_le hA) (by positivity)
    _ = A * (2 * Nat.divisorRpowBoundConst (ε / 2)) *
          ((n : ℝ) ^ (-((1 / 2 : ℝ) / 2)) * (M : ℝ) ^ (ε / 2) *
            (N : ℝ) ^ (1 / 2 + ε / 2)) := by ring
    _ ≤ A * (2 * Nat.divisorRpowBoundConst (ε / 2)) *
          ((24 : ℝ) ^ (ε / 2) * (n : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left (by simpa [M, N] using hrpow)
          (mul_nonneg hA (mul_nonneg zero_le_two hdiv_nn))
    _ = A * (2 * Nat.divisorRpowBoundConst (ε / 2) * (24 : ℝ) ^ (ε / 2)) * (n : ℝ) ^ ε := by ring

private lemma norm_branch_range_sum_le {a c p k : ℕ} {T : ℝ} (hT : 0 ≤ T) {gp gm : ℕ → ℂ}
    (hgp : ∀ r ∈ Finset.range (k * c + 1), 0 < deltaPlus (a : ℤ) c p r k → ‖gp r‖ ≤ T)
    (hgm : ∀ r ∈ Finset.range (k * c + 1), 0 < deltaMinus (a : ℤ) c p r k → ‖gm r‖ ≤ T) :
    ‖(∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k), gp r) +
      (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k), gm r)‖ ≤
      2 * ((k * c + 1 : ℕ) : ℝ) * T := by
  have hcard_p : (((Finset.range (k * c + 1)).filter
      (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k)).card : ℝ) ≤ (k * c + 1 : ℕ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hcard_m : (((Finset.range (k * c + 1)).filter
      (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k)).card : ℝ) ≤ (k * c + 1 : ℕ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hp_sum :
      ‖∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k), gp r‖ ≤
        ((k * c + 1 : ℕ) : ℝ) * T := by
    have hle : ∑ r ∈ (Finset.range (k * c + 1)).filter
          (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k), ‖gp r‖ ≤
        ∑ _r ∈ (Finset.range (k * c + 1)).filter
          (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k), T :=
      Finset.sum_le_sum fun r hr ↦ hgp r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2
    refine (norm_sum_le _ _).trans (hle.trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard_p hT
  have hm_sum :
      ‖∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k), gm r‖ ≤
        ((k * c + 1 : ℕ) : ℝ) * T := by
    have hle : ∑ r ∈ (Finset.range (k * c + 1)).filter
          (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k), ‖gm r‖ ≤
        ∑ _r ∈ (Finset.range (k * c + 1)).filter
          (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k), T :=
      Finset.sum_le_sum fun r hr ↦ hgm r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2
    refine (norm_sum_le _ _).trans (hle.trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard_m hT
  exact (norm_add_le _ _).trans (by linarith)

private lemma norm_sum_filter_Icc_sqrt_mul_le (N : ℕ) (P : ℕ → Prop) [DecidablePred P]
    {g : ℕ → ℂ} {A : ℝ} (hA : 0 ≤ A) {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p)
    (hp : ∀ p ∈ (Finset.Icc 1 N).filter P, ‖g p‖ ≤ A * w p) :
    ‖∑ p ∈ (Finset.Icc 1 N).filter P, g p‖ ≤ A * ∑ p ∈ Finset.Icc 1 N, w p :=
  calc
    ‖∑ p ∈ (Finset.Icc 1 N).filter P, g p‖
      ≤ ∑ p ∈ (Finset.Icc 1 N).filter P, ‖g p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ (Finset.Icc 1 N).filter P, A * w p := Finset.sum_le_sum hp
    _ ≤ ∑ p ∈ Finset.Icc 1 N, A * w p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun p _ _ ↦ mul_nonneg hA (hw p))
    _ = A * ∑ p ∈ Finset.Icc 1 N, w p := by rw [← Finset.mul_sum]

/-! ### 4. $O(n^\varepsilon)$ Small-Arc Contour Error Bounds -/

/-- Unconditional $O(n^\varepsilon)$ bound on `crankHatS1Err` for all `1 ≤ k ≤ 12` (`main.tex:745`).
-/
theorem norm_crankHatS1Err_le_rpow {k a c : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hodd : Odd c)
    (_ha0 : 0 < a) (_hac : a < c) (_hcop : Nat.Coprime a c) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ‖crankHatS1Err k a c n‖ ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C₂, hC₂, hsalie⟩ := norm_incomplete_sumB_kernel_le (half_pos hε) hodd
  have hB_pos := besBoundConst_pos hk1
  have hdiv_pos := Nat.divisorRpowBoundConst_pos (half_pos hε)
  let C : ℝ := (C₂ * besBoundConst k) *
    (2 * Nat.divisorRpowBoundConst (ε / 2) * (24 : ℝ) ^ (ε / 2))
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  set N : ℕ := Nat.sqrt n
  set M : ℕ := (24 * (n : ℤ) - (k : ℤ)).natAbs
  have hk_pos : (0 : ℝ) < (k : ℝ) / 24 := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  have hp_bd : ∀ p ∈ (Finset.Icc 1 N).filter (fun p ↦ c ∣ p),
      ‖sumB (a : ℤ) c p k (-n) 0 * chordBesselError k p n N ((k : ℝ) / 24)‖ ≤
        C₂ * besBoundConst k * (n : ℝ) ^ (-(k : ℝ) / 4) *
          (Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (-(1 / 2 : ℝ) + ε / 2)) := fun p hp ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hp1, hpN⟩, hcp⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hB : ‖sumB (a : ℤ) c p k (-n) 0‖ ≤
        C₂ * Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (1 / 2 + ε / 2) := by
      have hs := hsalie k (a : ℤ) (n : ℤ) 0 p hp1 hcp 1 0 ((p : ℤ) - 1)
      rw [filter_modNegInv_full_eq hp1 1] at hs
      simpa only [sumB_def, Int.cast_neg, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero]
        using hs
    have hE := norm_chordBesselError_le_rpow_quarter hk1 hk12 hn hp1 hpN hk_pos
    have hp_rpow : (p : ℝ) ^ (1 / 2 + ε / 2) / (p : ℝ) = (p : ℝ) ^ (-(1 / 2 : ℝ) + ε / 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (p : ℝ), ← Real.rpow_add hp_pos]
      congr 1; ring
    rw [norm_mul]
    calc
      ‖sumB (a : ℤ) c p k (-n) 0‖ * ‖chordBesselError k p n N ((k : ℝ) / 24)‖
        ≤ (C₂ * Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (1 / 2 + ε / 2)) *
            ((2 / (p : ℝ)) * Real.exp (2 * Real.pi + 2 * Real.pi * ((k : ℝ) / 24)) *
              ((2 : ℝ) ^ (3 / 2 : ℝ) / ((k : ℝ) + 2) + 2 / (k : ℝ)) *
              (5 : ℝ) ^ ((k : ℝ) / 4) * (n : ℝ) ^ (-(k : ℝ) / 4)) := by gcongr
      _ = C₂ * besBoundConst k * (n : ℝ) ^ (-(k : ℝ) / 4) *
            (Real.sqrt (Nat.gcd M p) * ((p : ℝ) ^ (1 / 2 + ε / 2) / (p : ℝ))) := by
          dsimp only [besBoundConst]; ring
      _ = C₂ * besBoundConst k * (n : ℝ) ^ (-(k : ℝ) / 4) *
            (Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (-(1 / 2 : ℝ) + ε / 2)) := by rw [hp_rpow]
  have hsum_le :
      ‖crankHatS1Err k a c n‖ ≤
        (C₂ * besBoundConst k) * (n : ℝ) ^ (-(k : ℝ) / 4) *
          ∑ p ∈ Finset.Icc 1 N,
            Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (-(1 / 2 : ℝ) + ε / 2) := by
    rw [crankHatS1Err_def, norm_mul, Complex.norm_I, one_mul]
    exact (norm_sum_filter_Icc_sqrt_mul_le N (fun p ↦ c ∣ p) (by positivity)
      (fun _ ↦ by positivity) hp_bd).trans_eq (by ring)
  exact rpow_quarter_divisor_finish hk1 hk12 hn hε (by positivity) hsum_le

/-- Unconditional $O(n^\varepsilon)$ bound on `crankHatS2Err` for all `1 ≤ k ≤ 12` (`main.tex:745`).
-/
theorem norm_crankHatS2Err_le_rpow {k a c : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hodd : Odd c)
    (_ha0 : 0 < a) (_hac : a < c) (hcop : Nat.Coprime a c) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ‖crankHatS2Err k a c n‖ ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C₁, hC₁, hsalie⟩ := norm_incomplete_dedekindOmega_sum_le (half_pos hε)
  have hc : 0 < c := hodd.pos
  have hcopZ : Int.gcd (a : ℤ) c = 1 := by simpa using hcop.gcd_eq_one
  have hB_pos := besBoundConst_pos hk1
  let C_br : ℝ := 4 * ((k * c + 1 : ℕ) : ℝ) * C₁ * besBoundConst k
  have hC_br_pos : 0 < C_br := by dsimp [C_br]; positivity
  let C : ℝ := C_br * (2 * Nat.divisorRpowBoundConst (ε / 2) * (24 : ℝ) ^ (ε / 2))
  have hdiv_pos := Nat.divisorRpowBoundConst_pos (half_pos hε)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  set N : ℕ := Nat.sqrt n
  set M : ℕ := (24 * (n : ℤ) - (k : ℤ)).natAbs
  have hbranch : ∀ (p : ℕ) (hp1 : 1 ≤ p) (hpN : p ≤ N) (m : ℤ) {δ : ℝ},
      0 < δ → δ ≤ (k : ℝ) / 24 →
      ‖sumD (a : ℤ) c p k (-n) m * chordBesselError k p n N δ‖ ≤
        C₁ * besBoundConst k * (n : ℝ) ^ (-(k : ℝ) / 4) *
          (Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (-(1 / 2 : ℝ) + ε / 2)) :=
    fun p hp1 hpN m {δ} hδ0 hδk ↦ by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have hD : ‖sumD (a : ℤ) c p k (-n) m‖ ≤
          C₁ * Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (1 / 2 + ε / 2) := by
        rw [sumD_def, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
        have hs := hsalie k (n : ℤ) m p hp1 1 0 ((p : ℤ) - 1)
        rw [filter_modNegInv_full_eq hp1 1] at hs
        simpa only [Int.cast_neg, Int.cast_natCast] using hs
      have hE : ‖chordBesselError k p n N δ‖ ≤
          (2 / (p : ℝ)) * Real.exp (2 * Real.pi + 2 * Real.pi * ((k : ℝ) / 24)) *
            ((2 : ℝ) ^ (3 / 2 : ℝ) / ((k : ℝ) + 2) + 2 / (k : ℝ)) *
            (5 : ℝ) ^ ((k : ℝ) / 4) * (n : ℝ) ^ (-(k : ℝ) / 4) :=
        (norm_chordBesselError_le_rpow_quarter hk1 hk12 hn hp1 hpN hδ0).trans (by gcongr)
      have hp_rpow : (p : ℝ) ^ (1 / 2 + ε / 2) / (p : ℝ) = (p : ℝ) ^ (-(1 / 2 : ℝ) + ε / 2) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one (p : ℝ), ← Real.rpow_add hp_pos]
        congr 1; ring
      rw [norm_mul]
      calc
        ‖sumD (a : ℤ) c p k (-n) m‖ * ‖chordBesselError k p n N δ‖
          ≤ (C₁ * Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (1 / 2 + ε / 2)) *
              ((2 / (p : ℝ)) * Real.exp (2 * Real.pi + 2 * Real.pi * ((k : ℝ) / 24)) *
                ((2 : ℝ) ^ (3 / 2 : ℝ) / ((k : ℝ) + 2) + 2 / (k : ℝ)) *
                (5 : ℝ) ^ ((k : ℝ) / 4) * (n : ℝ) ^ (-(k : ℝ) / 4)) := by gcongr
        _ = C₁ * besBoundConst k * (n : ℝ) ^ (-(k : ℝ) / 4) *
              (Real.sqrt (Nat.gcd M p) * ((p : ℝ) ^ (1 / 2 + ε / 2) / (p : ℝ))) := by
            dsimp only [besBoundConst]; ring
        _ = C₁ * besBoundConst k * (n : ℝ) ^ (-(k : ℝ) / 4) *
              (Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (-(1 / 2 : ℝ) + ε / 2)) := by rw [hp_rpow]
  have hp_bd : ∀ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p),
      ‖(∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
          sumD (a : ℤ) c p k (-n) (mPlus (a : ℤ) c p r) *
            chordBesselError k p n N (deltaPlus (a : ℤ) c p r k)) +
        (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
          sumD (a : ℤ) c p k (-n) (mMinus (a : ℤ) c p r) *
            chordBesselError k p n N (deltaMinus (a : ℤ) c p r k))‖ ≤
        (2 * ((k * c + 1 : ℕ) : ℝ) * (C₁ * besBoundConst k * (n : ℝ) ^ (-(k : ℝ) / 4))) *
          (Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (-(1 / 2 : ℝ) + ε / 2)) := fun p hp ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hp1, hpN⟩, hndvd⟩
    obtain ⟨hl_pos, hl_lt⟩ := paramL_pos_and_lt hc hndvd hcopZ
    exact (norm_branch_range_sum_le (by positivity)
      (fun r _ hr ↦ hbranch p hp1 hpN _ hr (deltaPlus_le_k_div hl_pos hl_lt))
      (fun r _ hr ↦ hbranch p hp1 hpN _ hr (deltaMinus_lt_k_div hl_pos hl_lt).le)).trans_eq
      (by ring)
  have hout : ‖2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ)‖ ≤ 2 := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.abs_sin_le_one (Real.pi * (a : ℝ) / (c : ℝ))]
  have hsum_le :
      ‖crankHatS2Err k a c n‖ ≤
        C_br * (n : ℝ) ^ (-(k : ℝ) / 4) *
          ∑ p ∈ Finset.Icc 1 N,
            Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (-(1 / 2 : ℝ) + ε / 2) := by
    rw [crankHatS2Err_def, norm_mul]
    have hsum := norm_sum_filter_Icc_sqrt_mul_le N (fun p ↦ ¬ c ∣ p) (by positivity)
      (fun _ ↦ by positivity) hp_bd
    exact (mul_le_mul hout hsum (norm_nonneg _) zero_le_two).trans_eq (by dsimp only [C_br]; ring)
  exact rpow_quarter_divisor_finish hk1 hk12 hn hε hC_br_pos.le hsum_le

/-! ### 5. $O(n^\varepsilon)$ Farey-Tail Error Bounds -/

private noncomputable def fareyTailIntK1 (p n N h : ℕ) (t : ℝ) : ℂ :=
  (∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..
      (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ))))),
    chordMainIntegrand 1 p n t Φ) +
   (∫ Φ in (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ))))..
      (1 / ((p : ℝ) * (N : ℝ))),
    chordMainIntegrand 1 p n t Φ)

private lemma fareyTailIntK1_def (p n N h : ℕ) (t : ℝ) :
    fareyTailIntK1 p n N h t =
      (∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..
          (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ))))),
        chordMainIntegrand 1 p n t Φ) +
       (∫ Φ in (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ))))..
          (1 / ((p : ℝ) * (N : ℝ))),
        chordMainIntegrand 1 p n t Φ) := rfl

private lemma norm_chordMainIntegrand_one_tail_le {p n : ℕ} (hp1 : 1 ≤ p) (hn : 1 ≤ n)
    (hpN : p ≤ Nat.sqrt n) {t Φ : ℝ} (ht0 : 0 ≤ t) (ht24 : t ≤ 1 / 24)
    (hΦ : 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + (p : ℝ))) ≤ |Φ|) :
    ‖chordMainIntegrand 1 p n t Φ‖ ≤
      (p : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (2 * Real.pi + Real.pi / 3) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz0 : chordZ p n Φ ≠ 0 := chordZ_ne_zero hp1 hn Φ
  have hsplit :
      2 * Real.pi / (p : ℂ) *
          (chordZ p n Φ * ((n : ℂ) - ((1 : ℕ) : ℂ) / 24) + (t : ℂ) / chordZ p n Φ) =
        2 * Real.pi / (p : ℂ) * (chordZ p n Φ * ((n : ℂ) - ((1 : ℕ) : ℂ) / 24)) +
          2 * Real.pi / ((p : ℂ) * chordZ p n Φ) * (t : ℂ) := by
    field_simp [hp0, hz0]
  have hre_tail : (2 * Real.pi / ((p : ℂ) * chordZ p n Φ) * (t : ℂ)).re ≤ Real.pi / 3 := by
    rw [show 2 * Real.pi / ((p : ℂ) * chordZ p n Φ) * (t : ℂ) =
        (((2 * Real.pi * t / (p : ℝ) : ℝ) : ℂ)) * ((1 : ℂ) / chordZ p n Φ) by
      push_cast; ring, Complex.re_ofReal_mul]
    have hre_le := re_inv_chordZ_le_four_mul hp1 hn hpN hΦ
    have hfac_nn : 0 ≤ 2 * Real.pi * t / (p : ℝ) := by positivity
    calc
      (2 * Real.pi * t / (p : ℝ)) * ((1 : ℂ) / chordZ p n Φ).re
        ≤ (2 * Real.pi * t / (p : ℝ)) * (4 * (p : ℝ)) := mul_le_mul_of_nonneg_left hre_le hfac_nn
      _ = 8 * Real.pi * t := by field_simp [hp_pos.ne']; ring
      _ ≤ 8 * Real.pi * (1 / 24) := by gcongr
      _ = Real.pi / 3 := by ring
  have hexp_tail :
      ‖Complex.exp (2 * Real.pi / ((p : ℂ) * chordZ p n Φ) * (t : ℂ))‖ ≤
        Real.exp (Real.pi / 3) := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hre_tail
  rw [chordMainIntegrand_def]
  simp only [Nat.cast_one]
  rw [show 2 * Real.pi / (p : ℂ) * (chordZ p n Φ * ((n : ℂ) - 1 / 24) + (t : ℂ) / chordZ p n Φ) =
      2 * Real.pi / (p : ℂ) * (chordZ p n Φ * ((n : ℂ) - ((1 : ℕ) : ℂ) / 24)) +
        2 * Real.pi / ((p : ℂ) * chordZ p n Φ) * (t : ℂ) by simpa using hsplit,
    Complex.exp_add, norm_mul, norm_mul, Real.exp_add]
  have h1 := norm_chordZ_cpow_one_le hp1 hn Φ
  have h2 := norm_exp_chord_main_mul_le 1 hp1 hn Φ
  simpa [mul_assoc] using mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
    hexp_tail (norm_nonneg _) (by positivity)

private lemma norm_sum_coprimeResidues_fareyTailInt_k1_le {p n : ℕ}
    (hp1 : 1 ≤ p) (hn : 1 ≤ n) (hpN : p ≤ Nat.sqrt n) {t : ℝ} (ht0 : 0 ≤ t) (ht24 : t ≤ 1 / 24)
    {f : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hL : ∀ ℓ : ℕ, ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
        ℓ < fareyLeftDenom (h : ℤ) p (Nat.sqrt n) + p), f h‖ ≤ B)
    (hR : ∀ ℓ : ℕ, ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
        ℓ < fareyRightDenom (h : ℤ) p (Nat.sqrt n) + p), f h‖ ≤ B) :
    ‖∑ h ∈ coprimeResidues p, f h * fareyTailIntK1 p n (Nat.sqrt n) h t‖ ≤
      8 * Real.exp (2 * Real.pi + Real.pi / 3) * (p : ℝ) ^ (-(1 / 2 : ℝ)) *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * B := by
  set N : ℕ := Nat.sqrt n
  have hN1 : 1 ≤ N := Nat.sqrt_pos.mpr hn
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcont : Continuous (chordMainIntegrand 1 p n t) :=
    continuous_chordMainIntegrand 1 p n hp1 hn t
  set M_pt : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) *
    Real.exp (2 * Real.pi + Real.pi / 3)
  have hM_pt_nn : 0 ≤ M_pt := by dsimp [M_pt]; positivity
  let IL : ℕ → ℂ := fun ℓ ↦
    ∫ Φ in (-(1 / ((p : ℝ) * (ℓ : ℝ))))..(-(1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ)))),
      chordMainIntegrand 1 p n t Φ
  let IR : ℕ → ℂ := fun ℓ ↦
    ∫ Φ in (1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ)))..(1 / ((p : ℝ) * (ℓ : ℝ))),
      chordMainIntegrand 1 p n t Φ
  have hpt_of : ∀ {ℓ : ℕ} {Φ : ℝ}, ℓ ∈ Finset.Ico N (N + p) →
      1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ)) ≤ |Φ| → ‖chordMainIntegrand 1 p n t Φ‖ ≤ M_pt :=
    fun {ℓ Φ} hℓ hlo ↦ by
      have hℓNp : ℓ + 1 ≤ N + p := (Finset.mem_Ico.mp hℓ).2
      have h1 : 1 / ((p : ℝ) * ((N : ℝ) + (p : ℝ))) ≤ 1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hℓNp) hp_pos.le)
      exact norm_chordMainIntegrand_one_tail_le hp1 hn hpN ht0 ht24 (h1.trans hlo)
  have hIL_bd : ∀ ℓ ∈ Finset.Ico N (N + p),
      ‖IL ℓ‖ ≤ M_pt * (1 / ((p : ℝ) * (ℓ : ℝ)) - 1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ))) :=
    fun ℓ hℓ ↦ by
      have hℓ1 : 1 ≤ ℓ := le_trans hN1 (Finset.mem_Ico.mp hℓ).1
      have hle : -(1 / ((p : ℝ) * (ℓ : ℝ))) ≤ -(1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ))) := by
        rw [neg_le_neg_iff]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ ℓ) hp_pos.le)
      have hpt : ∀ Φ ∈ Set.uIoc (-(1 / ((p : ℝ) * (ℓ : ℝ))))
          (-(1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ)))), ‖chordMainIntegrand 1 p n t Φ‖ ≤ M_pt :=
        fun Φ hΦ ↦ by
          rw [Set.uIoc_of_le hle] at hΦ
          have hΦ_neg : Φ < 0 := lt_of_le_of_lt hΦ.2
            (neg_lt_zero.mpr (one_div_pos.mpr (by positivity)))
          exact hpt_of hℓ (by rw [abs_of_neg hΦ_neg]; linarith [hΦ.2])
      have hlen : |-(1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ))) - -(1 / ((p : ℝ) * (ℓ : ℝ)))| =
          1 / ((p : ℝ) * (ℓ : ℝ)) - 1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ)) := by
        rw [abs_of_nonneg (by linarith)]; ring
      exact (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq (by rw [hlen])
  have hIR_bd : ∀ ℓ ∈ Finset.Ico N (N + p),
      ‖IR ℓ‖ ≤ M_pt * (1 / ((p : ℝ) * (ℓ : ℝ)) - 1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ))) :=
    fun ℓ hℓ ↦ by
      have hℓ1 : 1 ≤ ℓ := le_trans hN1 (Finset.mem_Ico.mp hℓ).1
      have hle : 1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ)) ≤ 1 / ((p : ℝ) * (ℓ : ℝ)) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ ℓ) hp_pos.le)
      have hpt : ∀ Φ ∈ Set.uIoc (1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ)))
          (1 / ((p : ℝ) * (ℓ : ℝ))), ‖chordMainIntegrand 1 p n t Φ‖ ≤ M_pt := fun Φ hΦ ↦ by
        rw [Set.uIoc_of_le hle] at hΦ
        have hΦ_pos : 0 < Φ := lt_trans (one_div_pos.mpr (by positivity)) hΦ.1
        exact hpt_of hℓ (by rw [abs_of_pos hΦ_pos]; linarith [hΦ.1])
      have hlen : |1 / ((p : ℝ) * (ℓ : ℝ)) - 1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ))| =
          1 / ((p : ℝ) * (ℓ : ℝ)) - 1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ)) :=
        abs_of_nonneg (by linarith)
      exact (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq (by rw [hlen])
  have hleft_eq :
      (∑ h ∈ coprimeResidues p, f h *
          ∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..
              (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ))))),
            chordMainIntegrand 1 p n t Φ) =
        ∑ ℓ ∈ Finset.Ico N (N + p),
          (∑ h ∈ (coprimeResidues p).filter
            (fun h : ℕ ↦ ℓ < fareyLeftDenom (h : ℤ) p N + p), f h) * IL ℓ := by
    have hterm : ∀ h ∈ coprimeResidues p,
        f h * (∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..
            (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ))))),
          chordMainIntegrand 1 p n t Φ) =
          ∑ ℓ ∈ Finset.Ico N (N + p),
            if ℓ < fareyLeftDenom (h : ℤ) p N + p then f h * IL ℓ else 0 := fun h _ ↦ by
      have hsp := integral_neg_inv_mul_eq_sum_Ico (g := chordMainIntegrand 1 p n t) hp1 hN1
        (lt_fareyLeftDenom_add (h : ℤ) hp1).le (hcont.intervalIntegrable _ _)
      have hsub : Finset.Ico N (fareyLeftDenom (h : ℤ) p N + p) =
          (Finset.Ico N (N + p)).filter (fun ℓ ↦ ℓ < fareyLeftDenom (h : ℤ) p N + p) := by
        ext ℓ; simp only [Finset.mem_Ico, Finset.mem_filter]
        have := fareyLeftDenom_le (h : ℤ) p N; omega
      push_cast at hsp
      rw [hsp, hsub, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp only [IL]; simp only [Nat.cast_add, Nat.cast_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_mul]
  have hright_eq :
      (∑ h ∈ coprimeResidues p, f h *
          ∫ Φ in (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ))))..
              (1 / ((p : ℝ) * (N : ℝ))),
            chordMainIntegrand 1 p n t Φ) =
        ∑ ℓ ∈ Finset.Ico N (N + p),
          (∑ h ∈ (coprimeResidues p).filter
            (fun h : ℕ ↦ ℓ < fareyRightDenom (h : ℤ) p N + p), f h) * IR ℓ := by
    have hterm : ∀ h ∈ coprimeResidues p,
        f h * (∫ Φ in (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ))))..
            (1 / ((p : ℝ) * (N : ℝ))),
          chordMainIntegrand 1 p n t Φ) =
          ∑ ℓ ∈ Finset.Ico N (N + p),
            if ℓ < fareyRightDenom (h : ℤ) p N + p then f h * IR ℓ else 0 := fun h _ ↦ by
      have hsp := integral_inv_mul_eq_sum_Ico (g := chordMainIntegrand 1 p n t) hp1 hN1
        (lt_fareyRightDenom_add (h : ℤ) hp1).le (hcont.intervalIntegrable _ _)
      have hsub : Finset.Ico N (fareyRightDenom (h : ℤ) p N + p) =
          (Finset.Ico N (N + p)).filter (fun ℓ ↦ ℓ < fareyRightDenom (h : ℤ) p N + p) := by
        ext ℓ; simp only [Finset.mem_Ico, Finset.mem_filter]
        have := fareyRightDenom_le (h : ℤ) p N; omega
      push_cast at hsp
      rw [hsp, hsub, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp only [IR]; simp only [Nat.cast_add, Nat.cast_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_mul]
  have hside_bd : ∀ {I : ℕ → ℂ} {P : ℕ → ℕ → Prop} [∀ ℓ, DecidablePred (P ℓ)],
      (∀ ℓ ∈ Finset.Ico N (N + p),
        ‖I ℓ‖ ≤ M_pt * (1 / ((p : ℝ) * (ℓ : ℝ)) - 1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ)))) →
      (∀ ℓ : ℕ, ‖∑ h ∈ (coprimeResidues p).filter (P ℓ), f h‖ ≤ B) →
      ‖∑ ℓ ∈ Finset.Ico N (N + p),
          (∑ h ∈ (coprimeResidues p).filter (P ℓ), f h) * I ℓ‖ ≤
        4 * Real.exp (2 * Real.pi + Real.pi / 3) * (p : ℝ) ^ (-(1 / 2 : ℝ)) *
          (n : ℝ) ^ (-(1 / 2 : ℝ)) * B := by
    intro I P _ hI hP
    calc
      ‖∑ ℓ ∈ Finset.Ico N (N + p), _‖
        ≤ ∑ ℓ ∈ Finset.Ico N (N + p),
            B * (M_pt * (1 / ((p : ℝ) * (ℓ : ℝ)) - 1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ)))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ hℓ ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul (hP ℓ) (hI ℓ hℓ) (norm_nonneg _) hB
      _ = B * M_pt * ∑ ℓ ∈ Finset.Ico N (N + p),
            (1 / ((p : ℝ) * (ℓ : ℝ)) - 1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ))) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
      _ ≤ B * M_pt * (4 / (n : ℝ)) := by gcongr; exact sum_Ico_tail_len_le hn hp1
      _ = 4 * Real.exp (2 * Real.pi + Real.pi / 3) * (p : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ)⁻¹) * B := by dsimp only [M_pt]; ring
      _ = 4 * Real.exp (2 * Real.pi + Real.pi / 3) * (p : ℝ) ^ (-(1 / 2 : ℝ)) *
            (n : ℝ) ^ (-(1 / 2 : ℝ)) * B := by
          rw [show (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ)⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) by
            rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; norm_num]
  have hsplit_sum :
      (∑ h ∈ coprimeResidues p, f h * fareyTailIntK1 p n N h t) =
        (∑ h ∈ coprimeResidues p, f h *
          ∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..
              (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ))))),
            chordMainIntegrand 1 p n t Φ) +
        (∑ h ∈ coprimeResidues p, f h *
          ∫ Φ in (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ))))..
              (1 / ((p : ℝ) * (N : ℝ))),
            chordMainIntegrand 1 p n t Φ) := by
    simp_rw [fareyTailIntK1, mul_add, Finset.sum_add_distrib]
  rw [hsplit_sum, hleft_eq, hright_eq]
  exact (norm_add_le _ _).trans (by
    linarith [hside_bd hIL_bd hL, hside_bd hIR_bd hR])

private lemma rpow_tail_divisor_finish {n : ℕ} {ε A X : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hA : 0 ≤ A)
    (hX : X ≤ A * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      ∑ p ∈ Finset.Icc 1 (Nat.sqrt n),
        Real.sqrt (Nat.gcd (24 * (n : ℤ) - (1 : ℤ)).natAbs p) * (p : ℝ) ^ (ε / 2)) :
    X ≤ A * (Nat.divisorRpowBoundConst (ε / 2) * (24 : ℝ) ^ (ε / 2)) * (n : ℝ) ^ ε := by
  set N : ℕ := Nat.sqrt n
  set M : ℕ := (24 * (n : ℤ) - (1 : ℤ)).natAbs
  have hN1 : 1 ≤ N := Nat.sqrt_pos.mpr hn
  have hM1 : 1 ≤ M := natAbs_twentyFour_mul_sub_pos hn (by decide)
  have hdiv_sum := sum_Icc_gcd_sqrt_mul_rpow_nonneg_le hM1 hN1 (half_pos hε)
  have hrpow := rpow_M_mul_N_le (k := 1) (by decide) hn hε (a := 1) zero_le_one
  calc
    X ≤ A * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          (Nat.divisorRpowBoundConst (ε / 2) * (M : ℝ) ^ (ε / 2) * (N : ℝ) ^ (1 + ε / 2)) :=
        hX.trans (mul_le_mul_of_nonneg_left hdiv_sum (by positivity))
    _ = A * Nat.divisorRpowBoundConst (ε / 2) *
          ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (M : ℝ) ^ (ε / 2) * (N : ℝ) ^ (1 + ε / 2)) := by ring
    _ ≤ A * Nat.divisorRpowBoundConst (ε / 2) * ((24 : ℝ) ^ (ε / 2) * (n : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left (by simpa [M, N] using hrpow)
          (mul_nonneg hA (Nat.divisorRpowBoundConst_pos (half_pos hε)).le)
    _ = A * (Nat.divisorRpowBoundConst (ε / 2) * (24 : ℝ) ^ (ε / 2)) * (n : ℝ) ^ ε := by ring

/-- Unconditional $O(n^\varepsilon)$ bound on `crankS1Tail` for all `1 ≤ k ≤ 12` (`main.tex:665`,
`L1076`). -/
theorem norm_crankS1Tail_le_rpow {k a c : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hodd : Odd c)
    (ha0 : 0 < a) (hac : a < c) (hcop : Nat.Coprime a c) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ‖crankS1Tail k a c n‖ ≤ C * (n : ℝ) ^ ε := by
  by_cases hk2 : 2 ≤ k
  · have hc3 : 3 ≤ c := by obtain ⟨m, rfl⟩ := hodd; omega
    have hlog_pos : 0 < 1 + Real.log (((c : ℝ) - 1) / 2) := by
      have hcR : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc3
      linarith [Real.log_nonneg (by linarith : 1 ≤ ((c : ℝ) - 1) / 2)]
    have hpi_den : 0 < Real.pi * (1 - Real.pi ^ 2 / 24) := by
      have := Real.pi_lt_d4
      nlinarith only [this, Real.pi_pos]
    let C : ℝ :=
      8 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 12) *
        (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24))
    have hC_pos : 0 < C := by dsimp [C]; positivity
    refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hexp_le : (n : ℝ) ^ ((2 - (k : ℝ)) / 4) ≤ (n : ℝ) ^ ε := by
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    refine (norm_crankS1Tail_le hk1 hk12 hodd ha0 hac hcop hn).trans ?_
    rw [explicitErrT6_def]
    calc
      8 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 12) *
          (1 + Real.log (((c : ℝ) - 1) / 2)) * (n : ℝ) ^ ((2 - (k : ℝ)) / 4) /
          (Real.pi * (1 - Real.pi ^ 2 / 24))
        = C * (n : ℝ) ^ ((2 - (k : ℝ)) / 4) := by dsimp only [C]; ring
      _ ≤ C * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_left hexp_le hC_pos.le
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    obtain ⟨C₂, hC₂, hsalie⟩ := norm_incomplete_sumB_kernel_le (half_pos hε) hodd
    have hdiv_pos := Nat.divisorRpowBoundConst_pos (half_pos hε)
    let A : ℝ := 16 * Real.exp (2 * Real.pi + Real.pi / 3) * C₂
    have hA_pos : 0 < A := by dsimp [A]; positivity
    let C : ℝ := A * (Nat.divisorRpowBoundConst (ε / 2) * (24 : ℝ) ^ (ε / 2))
    have hC_pos : 0 < C := by dsimp [C]; positivity
    refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
    set N : ℕ := Nat.sqrt n
    set M : ℕ := (24 * (n : ℤ) - (1 : ℤ)).natAbs
    have hp_bd : ∀ p ∈ (Finset.Icc 1 N).filter (fun p ↦ c ∣ p),
        ‖∑ h ∈ coprimeResidues p,
            sigmaOnePrefactor 1 a c p h n * fareyTailIntK1 p n N h ((1 : ℝ) / 24)‖ ≤
          A * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            (Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (ε / 2)) := fun p hp ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨hp1, hpN⟩, hcp⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      set B₀ : ℝ := C₂ * Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (1 / 2 + ε / 2)
      have hB₀_nn : 0 ≤ B₀ := by dsimp [B₀]; positivity
      have hL : ∀ ℓ : ℕ, ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
          ℓ < fareyLeftDenom (h : ℤ) p N + p), sigmaOnePrefactor 1 a c p h n‖ ≤ 2 * B₀ :=
        fun ℓ ↦ salie_filter_fareyLeft_lt_sum_le hB₀_nn fun σ₁ σ₂ ↦
          norm_sum_filter_sigmaOnePrefactor_le hsalie hp1 hcp (-1) σ₁ σ₂
      have hR : ∀ ℓ : ℕ, ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
          ℓ < fareyRightDenom (h : ℤ) p N + p), sigmaOnePrefactor 1 a c p h n‖ ≤ 2 * B₀ :=
        fun ℓ ↦ salie_filter_fareyRight_lt_sum_le hB₀_nn fun σ₁ σ₂ ↦
          norm_sum_filter_sigmaOnePrefactor_le hsalie hp1 hcp 1 σ₁ σ₂
      have htail := norm_sum_coprimeResidues_fareyTailInt_k1_le hp1 hn hpN (t := (1 : ℝ) / 24)
        (by norm_num) le_rfl (by positivity) hL hR
      have hp_pow : (p : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ) ^ (1 / 2 + ε / 2) = (p : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_add hp_pos]; congr 1; ring
      refine htail.trans_eq ?_
      dsimp only [A, B₀]
      calc
        8 * Real.exp (2 * Real.pi + Real.pi / 3) * (p : ℝ) ^ (-(1 / 2 : ℝ)) *
            (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            (2 * (C₂ * Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (1 / 2 + ε / 2)))
          = 16 * Real.exp (2 * Real.pi + Real.pi / 3) * C₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
              (Real.sqrt (Nat.gcd M p) *
                ((p : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ) ^ (1 / 2 + ε / 2))) := by ring
        _ = _ := by rw [hp_pow]
    have hsum_le :
        ‖crankS1Tail 1 a c n‖ ≤
          A * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            ∑ p ∈ Finset.Icc 1 N, Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (ε / 2) := by
      rw [crankS1Tail_def, norm_neg]
      simp only [Nat.cast_one, ← fareyTailIntK1_def]
      exact norm_sum_filter_Icc_sqrt_mul_le N (fun p ↦ c ∣ p) (by positivity)
        (fun _ ↦ by positivity) hp_bd
    exact rpow_tail_divisor_finish hn hε hA_pos.le hsum_le

/-- Unconditional $O(n^\varepsilon)$ bound on `crankS2Tail` for all `1 ≤ k ≤ 12`
(`main.tex:729–736`, `L1080`). -/
theorem norm_crankS2Tail_le_rpow {k a c : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hodd : Odd c)
    (ha0 : 0 < a) (hac : a < c) (hcop : Nat.Coprime a c) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ‖crankS2Tail k a c n‖ ≤ C * (n : ℝ) ^ ε := by
  have hc : 0 < c := hodd.pos
  by_cases hk2 : 2 ≤ k
  · have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
    have hden_pos : 0 < 1 - Real.exp (-2 * Real.pi / (c : ℝ)) := by
      have : Real.exp (-2 * Real.pi / (c : ℝ)) < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hc_pos)
      linarith
    let C : ℝ :=
      16 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * Real.exp (2 * Real.pi) *
        (Real.exp (2 * Real.pi * deltaZero c k) / (1 - Real.exp (-2 * Real.pi / (c : ℝ))))
    have hC_pos : 0 < C := by dsimp [C]; positivity
    refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hexp_le : (n : ℝ) ^ ((2 - (k : ℝ)) / 4) ≤ (n : ℝ) ^ ε := by
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    refine (norm_crankS2Tail_le hk1 hk12 hodd ha0 hac hcop hn).trans ?_
    rw [explicitErrT7_def]
    calc
      16 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * Real.exp (2 * Real.pi) *
          (n : ℝ) ^ ((2 - (k : ℝ)) / 4) *
          (Real.exp (2 * Real.pi * deltaZero c k) / (1 - Real.exp (-2 * Real.pi / (c : ℝ))))
        = C * (n : ℝ) ^ ((2 - (k : ℝ)) / 4) := by dsimp only [C]; ring
      _ ≤ C * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_left hexp_le hC_pos.le
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    obtain ⟨C₁, hC₁, hsalie⟩ := norm_incomplete_dedekindOmega_sum_le (half_pos hε)
    have hcopZ : Int.gcd (a : ℤ) c = 1 := by simpa using hcop.gcd_eq_one
    have hdiv_pos := Nat.divisorRpowBoundConst_pos (half_pos hε)
    let C_pre : ℝ := 64 * ((1 * c + 1 : ℕ) : ℝ) * Real.exp (2 * Real.pi + Real.pi / 3) * C₁
    have hC_pre_pos : 0 < C_pre := by dsimp [C_pre]; positivity
    let C : ℝ := C_pre * (Nat.divisorRpowBoundConst (ε / 2) * (24 : ℝ) ^ (ε / 2))
    have hC_pos : 0 < C := by dsimp [C]; positivity
    refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
    set N : ℕ := Nat.sqrt n
    set M : ℕ := (24 * (n : ℤ) - (1 : ℤ)).natAbs
    have hbranch : ∀ (p : ℕ) (hp1 : 1 ≤ p) (hpN : p ≤ N) (m : ℤ) {t : ℝ},
        0 ≤ t → t ≤ 1 / 24 →
        ‖∑ h ∈ coprimeResidues p,
            sigmaTwoBranchKernel 1 a c p h n m * fareyTailIntK1 p n N h t‖ ≤
          32 * Real.exp (2 * Real.pi + Real.pi / 3) * C₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            (Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (ε / 2)) :=
      fun p hp1 hpN m {t} ht0 ht24 ↦ by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
        set B₀ : ℝ := 2 * C₁ * Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (1 / 2 + ε / 2)
        have hB₀_nn : 0 ≤ B₀ := by dsimp [B₀]; positivity
        have hL : ∀ ℓ : ℕ, ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
            ℓ < fareyLeftDenom (h : ℤ) p N + p), sigmaTwoBranchKernel 1 a c p h n m‖ ≤ 2 * B₀ :=
          fun ℓ ↦ salie_filter_fareyLeft_lt_sum_le hB₀_nn fun σ₁ σ₂ ↦
            norm_sum_filter_sigmaTwoBranchKernel_le hsalie hp1 m (-1) σ₁ σ₂
        have hR : ∀ ℓ : ℕ, ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
            ℓ < fareyRightDenom (h : ℤ) p N + p), sigmaTwoBranchKernel 1 a c p h n m‖ ≤
              2 * B₀ :=
          fun ℓ ↦ salie_filter_fareyRight_lt_sum_le hB₀_nn fun σ₁ σ₂ ↦
            norm_sum_filter_sigmaTwoBranchKernel_le hsalie hp1 m 1 σ₁ σ₂
        have htail := norm_sum_coprimeResidues_fareyTailInt_k1_le hp1 hn hpN ht0 ht24
          (by positivity) hL hR
        have hp_pow :
            (p : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ) ^ (1 / 2 + ε / 2) = (p : ℝ) ^ (ε / 2) := by
          rw [← Real.rpow_add hp_pos]; congr 1; ring
        refine htail.trans_eq ?_
        dsimp only [B₀]
        calc
          8 * Real.exp (2 * Real.pi + Real.pi / 3) * (p : ℝ) ^ (-(1 / 2 : ℝ)) *
              (n : ℝ) ^ (-(1 / 2 : ℝ)) *
              (2 * (2 * C₁ * Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (1 / 2 + ε / 2)))
            = 32 * Real.exp (2 * Real.pi + Real.pi / 3) * C₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
                (Real.sqrt (Nat.gcd M p) *
                  ((p : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ) ^ (1 / 2 + ε / 2))) := by ring
          _ = _ := by rw [hp_pow]
    have hp_bd : ∀ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p),
        ‖∑ h ∈ coprimeResidues p,
            ((∑ r ∈ (Finset.range (1 * c + 1)).filter
                (fun r ↦ 0 < deltaPlus (a : ℤ) c p r 1),
                sigmaTwoBranchKernel 1 a c p h n (mPlus (a : ℤ) c p r) *
                  fareyTailIntK1 p n N h (deltaPlus (a : ℤ) c p r 1)) +
             (∑ r ∈ (Finset.range (1 * c + 1)).filter
                (fun r ↦ 0 < deltaMinus (a : ℤ) c p r 1),
                sigmaTwoBranchKernel 1 a c p h n (mMinus (a : ℤ) c p r) *
                  fareyTailIntK1 p n N h (deltaMinus (a : ℤ) c p r 1)))‖ ≤
          C_pre * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            (Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (ε / 2)) := fun p hp ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨hp1, hpN⟩, hndvd⟩
      obtain ⟨hl_pos, hl_lt⟩ := paramL_pos_and_lt hc hndvd hcopZ
      set T : ℝ := 32 * Real.exp (2 * Real.pi + Real.pi / 3) * C₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (ε / 2))
      have hT_nn : 0 ≤ T := by dsimp [T]; positivity
      rw [Finset.sum_add_distrib,
        Finset.sum_comm (s := coprimeResidues p)
          (t := (Finset.range (1 * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r 1)),
        Finset.sum_comm (s := coprimeResidues p)
          (t := (Finset.range (1 * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r 1))]
      refine (norm_branch_range_sum_le hT_nn
        (fun r _ hr ↦ hbranch p hp1 hpN _ hr.le
          ((deltaPlus_le_k_div (r := r) (k := 1) hl_pos hl_lt).trans_eq (by norm_num)))
        (fun r _ hr ↦ hbranch p hp1 hpN _ hr.le
          ((deltaMinus_lt_k_div (r := r) (k := 1) hl_pos hl_lt).le.trans_eq
            (by norm_num)))).trans_eq ?_
      dsimp only [C_pre, T]; ring
    have hsum_le :
        ‖crankS2Tail 1 a c n‖ ≤
          C_pre * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            ∑ p ∈ Finset.Icc 1 N, Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (ε / 2) := by
      rw [crankS2Tail_def, norm_neg]
      simp only [← fareyTailIntK1_def]
      exact norm_sum_filter_Icc_sqrt_mul_le N (fun p ↦ ¬ c ∣ p) (by positivity)
        (fun _ ↦ by positivity) hp_bd
    exact rpow_tail_divisor_finish hn hε hC_pre_pos.le hsum_le

end Papers.arxiv_2304_06316
