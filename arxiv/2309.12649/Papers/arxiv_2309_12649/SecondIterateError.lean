module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe and Dan Lascu,
"On the ψ-mixing coefficients of Rényi-type maps", arXiv:2309.12649 (v1),
https://arxiv.org/abs/2309.12649. Original paper copyright (c) 2023 Gabriela Ileana Sebe
and Dan Lascu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_12649.KernelSeriesBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Exact Hurwitz-Zeta Formula for $\varepsilon_{N, 2}$ and $\varepsilon_{2, 2}$

Exact Hurwitz-zeta evaluation of $\varepsilon_{N, 2}$ and specialization
$\varepsilon_{2, 2} = \frac{\pi^2}{6}\log 2 - 1$:

- `Papers.arxiv_2309_12649.renyiFutureError_two_eq`
- `Papers.arxiv_2309_12649.renyiFutureError_two_two_eq`

## Source correspondence

In `arXiv:2309.12649v1`:
- Section 4, lines 896–921: `renyiFutureError_two_eq`, `renyiFutureError_two_two_eq`.

## Formalization Notes

In `arXiv:2309.12649v1`, Section 4, line 920 truncates
$\varepsilon_{2, 2} = \zeta(2)\log 2 - 1 = (\pi^2 / 6)\log 2 - 1 \approx 0.14018125$ to $0.14018$
(`renyiFutureError_two_two_eq`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped unitInterval ENNReal NNReal Topology Interval

namespace Papers.arxiv_2309_12649

/-! ### 1. Exact Hurwitz-Zeta Formula for $\varepsilon_{N, 2}$ and $\varepsilon_{2, 2}$ -/

/-- Exact Hurwitz-zeta formula for $\varepsilon_{N, 2}$ (lines 904–914):
$$\varepsilon_{N, 2} = \max\left\{
\left|\left(1 + (N - 1)^2 \zeta(2, N)\right)\log\left(\frac{N}{N - 1}\right) - 1\right|,\
\left|\left(1 + N^2 \zeta(2, N + 1) - N \zeta(2, N)\right)
  \log\left(\frac{N}{N - 1}\right) - 1\right|
\right\}.$$ -/
theorem renyiFutureError_two_eq {N : ℕ} (hN : 2 ≤ N) :
    renyiFutureError N 2 =
      max
        (|(1 + ((N : ℝ) - 1) ^ 2 * (∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0)) *
            Real.log ((N : ℝ) / ((N : ℝ) - 1)) - 1|)
        (|(1 + (N : ℝ) ^ 2 * (∑' i : ℕ, if N + 1 ≤ i then 1 / (i : ℝ) ^ 2 else 0) -
              (N : ℝ) * (∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0)) *
            Real.log ((N : ℝ) / ((N : ℝ) - 1)) - 1|) := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  let L : ℝ := Real.log ((N : ℝ) / ((N : ℝ) - 1))
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hN1_pos).2 (by linarith))
  let ζN : ℝ := ∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0
  let ζN1 : ℝ := ∑' i : ℕ, if N + 1 ≤ i then 1 / (i : ℝ) ^ 2 else 0
  have hζ_rec : ζN = 1 / (N : ℝ) ^ 2 + ζN1 := hurwitz_two_succ N hN1
  have hlow_id : 1 + (N : ℝ) ^ 2 * ζN1 - (N : ℝ) * ζN = (N : ℝ) * ((N : ℝ) - 1) * ζN := by
    rw [hζ_rec]; field_simp [ne_of_gt hN_pos]
  have hratio_eq : ∀ t x : I,
      renyiIterateDensity N t 1 (x : ℝ) / renyiDensity N (x : ℝ) =
        renyiKernelSeries N x t * L := fun t x ↦ by
    rw [renyiIterateDensity_one_eq_tsum hN t x, renyiDensity_def]
    have hfactor : (∑' i : ℕ, if N ≤ i then
        ((t : ℝ) + (N : ℝ) - 1) / ((x : ℝ) + (i : ℝ) + (t : ℝ) - 1) ^ 2 else 0) =
        ((t : ℝ) + (N : ℝ) - 1) *
          ∑' i : ℕ, if N ≤ i then 1 / ((x : ℝ) + (i : ℝ) + (t : ℝ) - 1) ^ 2 else 0 := by
      rw [← tsum_mul_left]
      refine tsum_congr fun i ↦ ?_
      split_ifs <;> ring
    have ha : 0 < (x : ℝ) + (t : ℝ) - 1 + (N : ℝ) := by linarith [x.2.1, t.2.1]
    have hsumm : Summable fun i : ℕ ↦
        if N ≤ i then 1 / ((x : ℝ) + (i : ℝ) + (t : ℝ) - 1) ^ 2 else 0 := by
      have hsh : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + ((x : ℝ) + (t : ℝ) - 1 + (N : ℝ))) ^ 2 :=
        summable_inv_sq_shift _ ha
      refine ((summable_nat_add_iff N).1 ?_).of_nonneg_of_le
        (fun _ ↦ by split_ifs <;> positivity)
        (fun i ↦ by
          split_ifs with hi
          · exact le_rfl
          · exact div_nonneg zero_le_one (sq_nonneg _))
      refine hsh.congr fun k ↦ ?_
      simp only [Nat.cast_add]; congr 2; ring
    have hshift_tsum : (∑' i : ℕ, if N ≤ i then 1 / ((x : ℝ) + (i : ℝ) + (t : ℝ) - 1) ^ 2 else 0) =
        ∑' k : ℕ, 1 / ((x : ℝ) + (t : ℝ) + (N : ℝ) - 1 + (k : ℝ)) ^ 2 := by
      rw [← hsumm.sum_add_tsum_nat_add N]
      have hf0 : ∑ i ∈ Finset.range N,
          (if N ≤ i then 1 / ((x : ℝ) + (i : ℝ) + (t : ℝ) - 1) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by rw [Finset.mem_range] at hb; simp [not_le.2 hb]
      rw [hf0, zero_add]
      refine tsum_congr fun k ↦ ?_
      have hNk : N ≤ k + N := Nat.le_add_left N k
      simp only [hNk, ↓reduceIte, Nat.cast_add]; congr 2; ring
    rw [hfactor, hshift_tsum, renyiKernelSeries_shift hN x t, div_div_eq_mul_div, div_inv_eq_mul]
    dsimp [L]
    ring
  have hS00 := renyiKernelSeries_zero_zero hN
  have hS01 := renyiKernelSeries_zero_one N
  rw [renyiFutureError_eq_renyiDensityError hN (by norm_num)]
  refine le_antisymm ?_ ?_
  · refine renyiDensityError_le_of_forall (N := N) 2 fun t x ↦ ?_
    rw [show 2 - 1 = 1 from rfl, hratio_eq t x]
    have hlo : 1 + (N : ℝ) ^ 2 * ζN1 - (N : ℝ) * ζN ≤ renyiKernelSeries N x t := by
      rw [hlow_id, ← hS01]; exact zero_one_le_renyiKernelSeries hN x t
    have hhi : renyiKernelSeries N x t ≤ 1 + ((N : ℝ) - 1) ^ 2 * ζN := by
      rw [← hS00]; exact renyiKernelSeries_le_zero_zero hN x t
    dsimp [ζN, ζN1, L] at hlo hhi hL_pos
    rw [abs_le]
    constructor
    · have h1 : -max (|(1 + ((N : ℝ) - 1) ^ 2 * (∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0)) *
          Real.log ((N : ℝ) / ((N : ℝ) - 1)) - 1|)
          (|(1 + (N : ℝ) ^ 2 * (∑' i : ℕ, if N + 1 ≤ i then 1 / (i : ℝ) ^ 2 else 0) -
                (N : ℝ) * (∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0)) *
              Real.log ((N : ℝ) / ((N : ℝ) - 1)) - 1|) ≤
          (1 + (N : ℝ) ^ 2 * (∑' i : ℕ, if N + 1 ≤ i then 1 / (i : ℝ) ^ 2 else 0) -
                (N : ℝ) * (∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0)) *
              Real.log ((N : ℝ) / ((N : ℝ) - 1)) - 1 := by
        have := neg_abs_le
          ((1 + (N : ℝ) ^ 2 * (∑' i : ℕ, if N + 1 ≤ i then 1 / (i : ℝ) ^ 2 else 0) -
              (N : ℝ) * (∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0)) *
            Real.log ((N : ℝ) / ((N : ℝ) - 1)) - 1)
        linarith [le_max_right
          (|(1 + ((N : ℝ) - 1) ^ 2 * (∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0)) *
              Real.log ((N : ℝ) / ((N : ℝ) - 1)) - 1|)
          (|(1 + (N : ℝ) ^ 2 * (∑' i : ℕ, if N + 1 ≤ i then 1 / (i : ℝ) ^ 2 else 0) -
                (N : ℝ) * (∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0)) *
              Real.log ((N : ℝ) / ((N : ℝ) - 1)) - 1|)]
      nlinarith
    · have h2 : (1 + ((N : ℝ) - 1) ^ 2 * (∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0)) *
          Real.log ((N : ℝ) / ((N : ℝ) - 1)) - 1 ≤
          max (|(1 + ((N : ℝ) - 1) ^ 2 * (∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0)) *
              Real.log ((N : ℝ) / ((N : ℝ) - 1)) - 1|)
            (|(1 + (N : ℝ) ^ 2 * (∑' i : ℕ, if N + 1 ≤ i then 1 / (i : ℝ) ^ 2 else 0) -
                  (N : ℝ) * (∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0)) *
                Real.log ((N : ℝ) / ((N : ℝ) - 1)) - 1|) :=
        (le_abs_self _).trans (le_max_left _ _)
      nlinarith
  · apply max_le
    · have h := abs_renyiIterateDensity_div_sub_one_le hN 2 0 0
      rw [show 2 - 1 = 1 from rfl, hratio_eq 0 0, hS00] at h
      exact h
    · have h := abs_renyiIterateDensity_div_sub_one_le hN 2 1 0
      rw [show 2 - 1 = 1 from rfl, hratio_eq 1 0, hS01, ← hlow_id] at h
      exact h

/-- Exact value of $\varepsilon_{2, 2}$ (line 920):
$$\varepsilon_{2, 2} = \frac{\pi^2}{6} \log 2 - 1.$$ -/
theorem renyiFutureError_two_two_eq :
    renyiFutureError 2 2 = Real.pi ^ 2 / 6 * Real.log 2 - 1 := by
  rw [renyiFutureError_two_eq le_rfl]
  have hζ2 : (∑' i : ℕ, if 2 ≤ i then 1 / (i : ℝ) ^ 2 else 0) = Real.pi ^ 2 / 6 - 1 := by
    have hfull := hasSum_zeta_two.tsum_eq
    rw [← hasSum_zeta_two.summable.sum_add_tsum_nat_add 2] at hfull
    rw [← (summable_hurwitz_two 2).sum_add_tsum_nat_add 2]
    have hf_full : ∑ i ∈ Finset.range 2, 1 / (i : ℝ) ^ 2 = 1 := by simp [Finset.sum_range_succ]
    have hf_2 : ∑ i ∈ Finset.range 2, (if 2 ≤ i then 1 / (i : ℝ) ^ 2 else 0) = 0 := by
      simp [Finset.sum_range_succ]
    have htail : (∑' k : ℕ, (if 2 ≤ k + 2 then 1 / ((k + 2 : ℕ) : ℝ) ^ 2 else 0)) =
        ∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℝ) ^ 2 := tsum_congr fun k ↦ by simp
    rw [hf_2, zero_add, htail]; linarith
  have hζ3 : (∑' i : ℕ, if 2 + 1 ≤ i then 1 / (i : ℝ) ^ 2 else 0) = Real.pi ^ 2 / 6 - 5 / 4 := by
    have hrec := hurwitz_two_succ 2 (by norm_num); rw [hζ2] at hrec; linarith
  have hlog2 : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
  rw [hζ2, hζ3, hlog2]
  have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_ub : Real.pi < 3.15 := Real.pi_lt_d2
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hpi_sq : 3.1415 ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ hpi (by norm_num) (by norm_num)
  have hpi_sq_ub : Real.pi ^ 2 < 3.15 ^ 2 := pow_lt_pow_left₀ hpi_ub Real.pi_pos.le (by norm_num)
  have hpos1 : 0 ≤ (1 + (((2 : ℕ) : ℝ) - 1) ^ 2 * (Real.pi ^ 2 / 6 - 1)) * Real.log 2 - 1 := by
    rw [show 1 + (((2 : ℕ) : ℝ) - 1) ^ 2 * (Real.pi ^ 2 / 6 - 1) = Real.pi ^ 2 / 6 by norm_num]
    nlinarith
  have habs1 : |(1 + (((2 : ℕ) : ℝ) - 1) ^ 2 * (Real.pi ^ 2 / 6 - 1)) * Real.log 2 - 1| =
      Real.pi ^ 2 / 6 * Real.log 2 - 1 := by rw [abs_of_nonneg hpos1]; norm_num
  have habs2 : |(1 + ((2 : ℕ) : ℝ) ^ 2 * (Real.pi ^ 2 / 6 - 5 / 4) -
      ((2 : ℕ) : ℝ) * (Real.pi ^ 2 / 6 - 1)) * Real.log 2 - 1| ≤
      Real.pi ^ 2 / 6 * Real.log 2 - 1 := by
    rw [abs_le]; constructor <;> norm_num <;> nlinarith
  rw [habs1]; exact max_eq_left habs2

end Papers.arxiv_2309_12649
end
