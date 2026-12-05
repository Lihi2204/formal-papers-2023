module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Xue Peng, Renming Song, Yuan
Tan, "The asymptotic behavior of rarely visited edges of the simple random walk",
arXiv:2310.16657 (v2), https://arxiv.org/abs/2310.16657. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2310_16657/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Stirling Binomial Bounds and Logarithmic Asymptotics

This module isolates the Stirling-based binomial coefficient bounds, monotonicity of binomial
ratios, and logarithmic asymptotic estimates at scales `⌊b * log n⌋` and `⌊c * (log n)^2⌋`
used in `TailBounds` to establish Lemma 3.3, Theorem 1.2, and Remark 3.6 of Ze-Chun Hu, Xue Peng,
Renming Song, and Yuan Tan, *The asymptotic behavior of rarely visited edges of the simple random
walk* (`arXiv:2310.16657v2`).

## Main declarations

- `Papers.arxiv_2310_16657.choose_mul_choose_le`: monotonicity of the ratio
  `m.choose k' / m.choose k''` for `k' ≤ k'' ≤ M ≤ m`.
- `Papers.arxiv_2310_16657.tendsto_log_nat_atTop`: `Real.log n → ∞` as `n → ∞`.
- `Papers.arxiv_2310_16657.tendsto_floor_mul_log_div`: `⌊b * Real.log n⌋₊ / Real.log n → b`.
- `Papers.arxiv_2310_16657.tendsto_choose_log_ratio`: logarithmic asymptotic rate of
  `((1 / 2) * Real.log n) ^ ⌊b * Real.log n⌋₊ /`
  `(⌊c * (Real.log n) ^ 2⌋₊).choose ⌊b * Real.log n⌋₊`.
- `Papers.arxiv_2310_16657.eventually_lt_rpow_of_tendsto_log_div`,
  `Papers.arxiv_2310_16657.eventually_rpow_lt_of_tendsto_log_div`,
  `Papers.arxiv_2310_16657.eventually_lt_const_of_tendsto_log_div`: conversion of
  `Real.log (f n) / Real.log n → L₀` into eventual polynomial and constant bounds.
- `Papers.arxiv_2310_16657.one_sub_add_mul_log_pos`,
  `Papers.arxiv_2310_16657.mul_log_sub_pos`: strict positivity inequalities for the logarithmic
  rate functions `1 - x + x * log x` on `(0, 1)` and `(1 + δ) * log (1 + δ) - δ` on `(0, ∞)`.
- `Papers.arxiv_2310_16657.tendsto_choose_pair_ratio_log_div`: logarithmic asymptotic rate of the
  pairwise binomial moment comparison ratio.

## Source correspondence

`Rarely-visited-edges_2026-1-19.tex` (`arXiv:2310.16657v2`):
- Section 3.1, Lemma 3.3 proof (lines 666–735) and Section 3.2, Theorem 1.2
  proof (lines 759–872): Stirling binomial bounds and logarithmic asymptotics supporting
  `lem_tail_part_estimates`, `thm_inequality_of_alpha`, and `rem_alpha_positive`.
-/

public section

open Filter
open scoped Nat Topology

namespace Papers.arxiv_2310_16657

/-! ### Stirling factorial and binomial coefficient bounds -/

section StirlingBinomial

private lemma factorial_bounds_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n ≤ (n ! : ℝ) ∧
      (n ! : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  refine ⟨?_, ?_⟩
  · have hst := Stirling.le_factorial_stirling n
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hsqrt_le : Real.sqrt n ≤ Real.sqrt (2 * Real.pi * n) := by
      calc
        Real.sqrt n = Real.sqrt 1 * Real.sqrt n := by simp
        _ ≤ Real.sqrt (2 * Real.pi) * Real.sqrt n :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpi) (Real.sqrt_nonneg _)
        _ = Real.sqrt (2 * Real.pi * n) := (Real.sqrt_mul (by positivity) _).symm
    exact (mul_le_mul_of_nonneg_right hsqrt_le (by positivity)).trans hst
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hant := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
    simp only [Function.comp_apply, Stirling.stirlingSeq_one] at hant
    have hden_pos :
        0 < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) *
          (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
      positivity
    rw [Stirling.stirlingSeq, div_le_iff₀ hden_pos] at hant
    have hsqrt2 :
        Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
      Real.sqrt_mul zero_le_two _
    calc
      ((m + 1)! : ℝ)
        ≤ Real.exp 1 / Real.sqrt 2 *
            (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) *
              (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) :=
          hant
      _ = Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) *
            (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
          rw [hsqrt2]
          field_simp

private lemma sqrt_le_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

private noncomputable def binomMainTerm (M k : ℕ) : ℝ :=
  (M : ℝ) ^ M / ((k : ℝ) ^ k * ((M - k : ℕ) : ℝ) ^ (M - k))

private lemma binomMainTerm_pos {M k : ℕ} (hk : 1 ≤ k) (hkM : k + 1 ≤ M) :
    0 < binomMainTerm M k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hmk_pos : (0 : ℝ) < ((M - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < M - k by omega)
  unfold binomMainTerm
  positivity

private lemma choose_bounds_of_pos {M k : ℕ} (hk : 1 ≤ k) (hkM : k + 1 ≤ M) :
    (1 / ((Real.exp 1) ^ 2 * (M : ℝ) ^ 2)) * binomMainTerm M k ≤ (M.choose k : ℝ) ∧
      (M.choose k : ℝ) ≤ Real.exp 1 * (M : ℝ) * binomMainTerm M k := by
  have hk_le : k ≤ M := Nat.le_of_lt hkM
  have hM1 : 1 ≤ M := le_trans hk hk_le
  have hmk1 : 1 ≤ M - k := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hmk_pos : (0 : ℝ) < ((M - k : ℕ) : ℝ) := by exact_mod_cast hmk1
  have hchoose_eq : (M.choose k : ℝ) = (M ! : ℝ) / ((k ! : ℝ) * ((M - k)! : ℝ)) := by
    have hnat : ((M.choose k * k ! * (M - k)! : ℕ) : ℝ) = (M ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
    push_cast at hnat
    have hden : (k ! : ℝ) * ((M - k)! : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hden]
    linarith
  have hexp_cancel :
      ((M : ℝ) / Real.exp 1) ^ M /
        (((k : ℝ) / Real.exp 1) ^ k * (((M - k : ℕ) : ℝ) / Real.exp 1) ^ (M - k)) =
      binomMainTerm M k := by
    unfold binomMainTerm
    simp only [div_pow]
    have hpow : (Real.exp 1) ^ k * (Real.exp 1) ^ (M - k) = (Real.exp 1) ^ M := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    have hne1 : (Real.exp 1) ^ M ≠ 0 := by positivity
    have hne2 : (Real.exp 1) ^ k ≠ 0 := by positivity
    have hne3 : (Real.exp 1) ^ (M - k) ≠ 0 := by positivity
    have hne4 : (k : ℝ) ^ k ≠ 0 := by positivity
    have hne5 : ((M - k : ℕ) : ℝ) ^ (M - k) ≠ 0 := by positivity
    calc
      (M : ℝ) ^ M / Real.exp 1 ^ M /
          ((k : ℝ) ^ k / Real.exp 1 ^ k *
            (((M - k : ℕ) : ℝ) ^ (M - k) / Real.exp 1 ^ (M - k)))
        = (M : ℝ) ^ M * (Real.exp 1 ^ k * Real.exp 1 ^ (M - k)) /
            (Real.exp 1 ^ M * ((k : ℝ) ^ k * ((M - k : ℕ) : ℝ) ^ (M - k))) := by field_simp
      _ = (M : ℝ) ^ M * Real.exp 1 ^ M /
            (Real.exp 1 ^ M * ((k : ℝ) ^ k * ((M - k : ℕ) : ℝ) ^ (M - k))) := by rw [hpow]
      _ = (M : ℝ) ^ M / ((k : ℝ) ^ k * ((M - k : ℕ) : ℝ) ^ (M - k)) := by field_simp
  obtain ⟨hM_lo, hM_hi⟩ := factorial_bounds_of_pos hM1
  obtain ⟨hk_lo, hk_hi⟩ := factorial_bounds_of_pos hk
  obtain ⟨hmk_lo, hmk_hi⟩ := factorial_bounds_of_pos hmk1
  have hsqrtM_ge : 1 ≤ Real.sqrt (M : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM1)
  have hsqrtk_ge : 1 ≤ Real.sqrt (k : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk)
  have hsqrtmk_ge : 1 ≤ Real.sqrt ((M - k : ℕ) : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ ((M - k : ℕ) : ℝ) by exact_mod_cast hmk1)
  have hsqrtM_le : Real.sqrt (M : ℝ) ≤ (M : ℝ) := sqrt_le_of_one_le (by exact_mod_cast hM1)
  have hsqrtk_le : Real.sqrt (k : ℝ) ≤ (M : ℝ) :=
    (sqrt_le_of_one_le (by exact_mod_cast hk)).trans (by exact_mod_cast hk_le)
  have hsqrtmk_le : Real.sqrt ((M - k : ℕ) : ℝ) ≤ (M : ℝ) :=
    (sqrt_le_of_one_le (by exact_mod_cast hmk1)).trans (by exact_mod_cast Nat.sub_le M k)
  refine ⟨?_, ?_⟩
  · have hden_le : (k ! : ℝ) * ((M - k)! : ℝ) ≤ (Real.exp 1) ^ 2 * (M : ℝ) ^ 2 *
        (((k : ℝ) / Real.exp 1) ^ k * (((M - k : ℕ) : ℝ) / Real.exp 1) ^ (M - k)) := by
      calc
        (k ! : ℝ) * ((M - k)! : ℝ)
          ≤ (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) *
              (Real.exp 1 * Real.sqrt (M - k : ℕ) *
                (((M - k : ℕ) : ℝ) / Real.exp 1) ^ (M - k)) :=
            mul_le_mul hk_hi hmk_hi (by positivity) (by positivity)
        _ = (Real.exp 1) ^ 2 * Real.sqrt k * Real.sqrt (M - k : ℕ) *
              (((k : ℝ) / Real.exp 1) ^ k * (((M - k : ℕ) : ℝ) / Real.exp 1) ^ (M - k)) := by ring
        _ ≤ (Real.exp 1) ^ 2 * (M : ℝ) * (M : ℝ) *
              (((k : ℝ) / Real.exp 1) ^ k * (((M - k : ℕ) : ℝ) / Real.exp 1) ^ (M - k)) := by
            gcongr
        _ = (Real.exp 1) ^ 2 * (M : ℝ) ^ 2 *
              (((k : ℝ) / Real.exp 1) ^ k * (((M - k : ℕ) : ℝ) / Real.exp 1) ^ (M - k)) := by ring
    have hnum_ge : ((M : ℝ) / Real.exp 1) ^ M ≤ (M ! : ℝ) :=
      (by ring : ((M : ℝ) / Real.exp 1) ^ M = 1 * ((M : ℝ) / Real.exp 1) ^ M).trans_le
        ((mul_le_mul_of_nonneg_right hsqrtM_ge (by positivity)).trans hM_lo)
    rw [hchoose_eq, ← hexp_cancel]
    calc
      1 / ((Real.exp 1) ^ 2 * (M : ℝ) ^ 2) *
          (((M : ℝ) / Real.exp 1) ^ M /
            (((k : ℝ) / Real.exp 1) ^ k * (((M - k : ℕ) : ℝ) / Real.exp 1) ^ (M - k)))
        = ((M : ℝ) / Real.exp 1) ^ M / ((Real.exp 1) ^ 2 * (M : ℝ) ^ 2 *
            (((k : ℝ) / Real.exp 1) ^ k * (((M - k : ℕ) : ℝ) / Real.exp 1) ^ (M - k))) := by ring
      _ ≤ (M ! : ℝ) / ((k ! : ℝ) * ((M - k)! : ℝ)) :=
          div_le_div₀ (by positivity) hnum_ge (by positivity) hden_le
  · have hden_ge :
        ((k : ℝ) / Real.exp 1) ^ k * (((M - k : ℕ) : ℝ) / Real.exp 1) ^ (M - k) ≤
          (k ! : ℝ) * ((M - k)! : ℝ) := by
      have h1 : ((k : ℝ) / Real.exp 1) ^ k ≤ Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k :=
        (by ring : ((k : ℝ) / Real.exp 1) ^ k = 1 * ((k : ℝ) / Real.exp 1) ^ k).trans_le
          (mul_le_mul_of_nonneg_right hsqrtk_ge (by positivity))
      have h2 : (((M - k : ℕ) : ℝ) / Real.exp 1) ^ (M - k) ≤
          Real.sqrt (M - k : ℕ) * (((M - k : ℕ) : ℝ) / Real.exp 1) ^ (M - k) :=
        (by ring : (((M - k : ℕ) : ℝ) / Real.exp 1) ^ (M - k) =
          1 * (((M - k : ℕ) : ℝ) / Real.exp 1) ^ (M - k)).trans_le
          (mul_le_mul_of_nonneg_right hsqrtmk_ge (by positivity))
      exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans
        (mul_le_mul hk_lo hmk_lo (by positivity) (by positivity))
    have hnum_le : (M ! : ℝ) ≤ Real.exp 1 * (M : ℝ) * ((M : ℝ) / Real.exp 1) ^ M :=
      hM_hi.trans (by gcongr)
    rw [hchoose_eq, ← hexp_cancel]
    calc
      (M ! : ℝ) / ((k ! : ℝ) * ((M - k)! : ℝ))
        ≤ (Real.exp 1 * (M : ℝ) * ((M : ℝ) / Real.exp 1) ^ M) /
            (((k : ℝ) / Real.exp 1) ^ k * (((M - k : ℕ) : ℝ) / Real.exp 1) ^ (M - k)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = Real.exp 1 * (M : ℝ) * (((M : ℝ) / Real.exp 1) ^ M /
            (((k : ℝ) / Real.exp 1) ^ k * (((M - k : ℕ) : ℝ) / Real.exp 1) ^ (M - k))) := by ring

private lemma succ_mul_choose_eq_self {j k : ℕ} (hk : k ≤ j) :
    (j + 1) * j.choose k = (j + 1).choose k * (j + 1 - k) := by
  have hpos : 0 < k ! * (j - k)! := Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (j - k))
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hsub : j + 1 - k = (j - k) + 1 := by omega
  calc
    ((j + 1) * j.choose k) * (k ! * (j - k)!)
      = (j + 1) * (j.choose k * k ! * (j - k)!) := by ring
    _ = (j + 1) * j ! := by rw [Nat.choose_mul_factorial_mul_factorial hk]
    _ = (j + 1)! := (Nat.factorial_succ j).symm
    _ = (j + 1).choose k * k ! * (j + 1 - k)! :=
        (Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hk)).symm
    _ = (j + 1).choose k * k ! * ((j + 1 - k) * (j - k)!) := by rw [hsub, Nat.factorial_succ]
    _ = ((j + 1).choose k * (j + 1 - k)) * (k ! * (j - k)!) := by ring

/-- Monotonicity of binomial coefficient ratios: for `k' ≤ k'' ≤ M ≤ m`, we have
`m.choose k' * M.choose k'' ≤ m.choose k'' * M.choose k'`. -/
theorem choose_mul_choose_le {k' k'' M m : ℕ}
    (hk : k' ≤ k'') (hkM : k'' ≤ M) (hMm : M ≤ m) :
    m.choose k' * M.choose k'' ≤ m.choose k'' * M.choose k' := by
  induction m, hMm using Nat.le_induction with
  | base => exact Nat.le_of_eq (Nat.mul_comm _ _)
  | succ j hMj ih =>
    have h1 := succ_mul_choose_eq_self (show k' ≤ j by omega)
    have h2 := succ_mul_choose_eq_self (show k'' ≤ j by omega)
    have hstep :
        ((j + 1).choose k' * M.choose k'') * (j + 1 - k'') ≤
          ((j + 1).choose k'' * M.choose k') * (j + 1 - k'') := by
      calc
        ((j + 1).choose k' * M.choose k'') * (j + 1 - k'')
          ≤ ((j + 1).choose k' * M.choose k'') * (j + 1 - k') :=
            Nat.mul_le_mul_left _ (by omega)
        _ = ((j + 1).choose k' * (j + 1 - k')) * M.choose k'' := by ring
        _ = (j + 1) * (j.choose k' * M.choose k'') := by rw [← h1]; ring
        _ ≤ (j + 1) * (j.choose k'' * M.choose k') := Nat.mul_le_mul_left _ ih
        _ = ((j + 1).choose k'' * (j + 1 - k'')) * M.choose k' := by rw [← mul_assoc, h2]
        _ = ((j + 1).choose k'' * M.choose k') * (j + 1 - k'') := by ring
    exact Nat.le_of_mul_le_mul_right hstep (by omega)

end StirlingBinomial

/-! ### Logarithmic asymptotics of binomial coefficients at `⌊c (log n)^2⌋` and `⌊b log n⌋` -/

section LogAsymptotics

/-- As `n → ∞`, `Real.log n` diverges to `+∞`. -/
theorem tendsto_log_nat_atTop : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- For `0 < b`, the scaled floor `⌊b * Real.log n⌋₊ / Real.log n` converges to `b`. -/
theorem tendsto_floor_mul_log_div {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ ((⌊b * Real.log n⌋₊ : ℝ) / Real.log n)) atTop (𝓝 b) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop := tendsto_log_nat_atTop
  have hblog : Tendsto (fun n : ℕ ↦ b * Real.log n) atTop atTop := hlog.const_mul_atTop hb
  have hlow : Tendsto (fun n : ℕ ↦ b - 1 / Real.log n) atTop (𝓝 b) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog
    simpa using (tendsto_const_nhds (x := b)).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hlog.eventually_gt_atTop 1, hblog.eventually_ge_atTop 0] with n hn1 hbn0
    have hfl : b * Real.log n - 1 < (⌊b * Real.log n⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hsub : b - 1 / Real.log n = (b * Real.log n - 1) / Real.log n := by
      have hne : Real.log n ≠ 0 := by linarith
      rw [sub_div, mul_div_cancel_right₀ b hne]
    rw [hsub]
    exact div_le_div_of_nonneg_right hfl.le (by positivity)
  · filter_upwards [hlog.eventually_gt_atTop 1, hblog.eventually_ge_atTop 0] with n hn1 hbn0
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le hbn0

private lemma tendsto_floor_mul_log_sq_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ ((⌊c * (Real.log n) ^ 2⌋₊ : ℝ) / (Real.log n) ^ 2)) atTop (𝓝 c) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop := tendsto_log_nat_atTop
  have hsq : Tendsto (fun n : ℕ ↦ (Real.log n) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlog
  have hcsq : Tendsto (fun n : ℕ ↦ c * (Real.log n) ^ 2) atTop atTop := hsq.const_mul_atTop hc
  have hlow : Tendsto (fun n : ℕ ↦ c - 1 / (Real.log n) ^ 2) atTop (𝓝 c) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (Real.log n) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsq
    simpa using (tendsto_const_nhds (x := c)).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hsq.eventually_gt_atTop 1, hcsq.eventually_ge_atTop 0] with n hn1 hcn0
    have hfl : c * (Real.log n) ^ 2 - 1 < (⌊c * (Real.log n) ^ 2⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hsub : c - 1 / (Real.log n) ^ 2 = (c * (Real.log n) ^ 2 - 1) / (Real.log n) ^ 2 := by
      have hne : (Real.log n) ^ 2 ≠ 0 := by positivity
      rw [sub_div, mul_div_cancel_right₀ c hne]
    rw [hsub]
    exact div_le_div_of_nonneg_right hfl.le (by positivity)
  · filter_upwards [hsq.eventually_gt_atTop 1, hcsq.eventually_ge_atTop 0] with n hn1 hcn0
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le hcn0

private lemma log_binomMainTerm_eq {M k : ℕ} (hk : 1 ≤ k) (hkM : k + 1 ≤ M) :
    Real.log (binomMainTerm M k) =
      (k : ℝ) * Real.log ((M : ℝ) / (k : ℝ)) -
        ((M - k : ℕ) : ℝ) * Real.log (1 - (k : ℝ) / (M : ℝ)) := by
  have hk_le : k ≤ M := Nat.le_of_lt hkM
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hmk_pos : (0 : ℝ) < ((M - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < M - k by omega)
  have hsub : ((M - k : ℕ) : ℝ) = (M : ℝ) - (k : ℝ) := Nat.cast_sub hk_le
  have hM_eq : (M : ℝ) = (k : ℝ) + ((M - k : ℕ) : ℝ) := by linarith
  have hdiv_sub : ((M - k : ℕ) : ℝ) / (M : ℝ) = 1 - (k : ℝ) / (M : ℝ) := by
    rw [hsub, sub_div, div_self hM_pos.ne']
  unfold binomMainTerm
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_div hM_pos.ne' hk_pos.ne',
    ← hdiv_sub, Real.log_div hmk_pos.ne' hM_pos.ne']
  nth_rw 1 [hM_eq]
  ring

private lemma tendsto_log_one_add_div :
    Tendsto (fun x : ℝ ↦ Real.log (1 + x) / x) (𝓝[≠] 0) (𝓝 1) := by
  have h1 : HasDerivAt Real.log (1 : ℝ)⁻¹ ((1 : ℝ) + (0 : ℝ)) := by
    rw [add_zero]
    exact Real.hasDerivAt_log (by norm_num)
  have hd : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) 1 0 := by
    simpa [Function.comp_def] using h1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add 1)
  have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hd
  simpa [div_eq_inv_mul] using hsl

private lemma tendsto_log_log_div_log :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log n) / Real.log n) atTop (𝓝 0) := by
  have hlog := tendsto_log_nat_atTop
  have hsqrt : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt (Real.log n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hlog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt ?_ ?_
  · filter_upwards [hlog.eventually_ge_atTop 1] with n hL1
    exact div_nonneg (Real.log_nonneg hL1) (by linarith)
  · filter_upwards [hlog.eventually_ge_atTop 1] with n hL1
    have hL_pos : 0 < Real.log n := by linarith
    set t : ℝ := Real.sqrt (Real.log n)
    have ht1 : 1 ≤ t := Real.one_le_sqrt.mpr hL1
    have htsq : t ^ 2 = Real.log n := Real.sq_sqrt hL_pos.le
    have hlog_t : Real.log t ≤ t :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hlog_L : Real.log (Real.log n) ≤ 2 * t := by
      rw [← htsq, Real.log_pow, Nat.cast_ofNat]
      linarith
    calc
      Real.log (Real.log n) / Real.log n ≤ (2 * t) / t ^ 2 := by
        rw [htsq]
        exact div_le_div_of_nonneg_right hlog_L hL_pos.le
      _ = 2 / t := by
        have ht_ne : t ≠ 0 := by positivity
        field_simp

/-- For `0 < b` and `0 < c`, the normalized log ratio of
`((1 / 2) * Real.log n) ^ ⌊b * Real.log n⌋₊` to
`(⌊c * (Real.log n) ^ 2⌋₊).choose ⌊b * Real.log n⌋₊` converges to
`b * Real.log (b / (2 * c)) - b`. -/
theorem tendsto_choose_log_ratio {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦
      ((⌊b * Real.log n⌋₊ : ℝ) * Real.log ((1 / 2) * Real.log n) -
        Real.log (((⌊c * (Real.log n) ^ 2⌋₊).choose (⌊b * Real.log n⌋₊) : ℝ))) / Real.log n)
      atTop (𝓝 (b * Real.log (b / (2 * c)) - b)) := by
  let M : ℕ → ℕ := fun n ↦ ⌊c * (Real.log n) ^ 2⌋₊
  let k : ℕ → ℕ := fun n ↦ ⌊b * Real.log n⌋₊
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop := tendsto_log_nat_atTop
  have hk_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.log n) atTop (𝓝 b) :=
    tendsto_floor_mul_log_div hb
  have hM_lim : Tendsto (fun n : ℕ ↦ (M n : ℝ) / (Real.log n) ^ 2) atTop (𝓝 c) :=
    tendsto_floor_mul_log_sq_div hc
  have h_pos_ev : ∀ᶠ n : ℕ in atTop,
      2 ≤ Real.log n ∧ 1 ≤ k n ∧ k n + 1 ≤ M n := by
    have hk_ev : ∀ᶠ n : ℕ in atTop, b / 2 < (k n : ℝ) / Real.log n :=
      hk_lim.eventually (lt_mem_nhds (by linarith))
    have hM_ev : ∀ᶠ n : ℕ in atTop, c / 2 < (M n : ℝ) / (Real.log n) ^ 2 :=
      hM_lim.eventually (lt_mem_nhds (by linarith))
    filter_upwards [hlog.eventually_ge_atTop 2, hlog.eventually_gt_atTop (2 / b),
      hlog.eventually_gt_atTop (2 * (b + 1) / c), hk_ev, hM_ev] with n hL2 hLb hLc hk_gt hM_gt
    have hL_pos : 0 < Real.log n := by linarith
    have hk_pos_r : 1 < (k n : ℝ) := by
      have h1 : (b / 2) * Real.log n < (k n : ℝ) := (lt_div_iff₀ hL_pos).mp hk_gt
      have h2 : 1 < (b / 2) * Real.log n := by have := (div_lt_iff₀ hb).mp hLb; linarith
      linarith
    have hk1 : 1 ≤ k n := by exact_mod_cast hk_pos_r.le
    have hM_gt_r : (k n : ℝ) + 1 < (M n : ℝ) := by
      have hk_le_r : (k n : ℝ) ≤ b * Real.log n := Nat.floor_le (by positivity)
      have hM_lo : (c / 2) * (Real.log n) ^ 2 < (M n : ℝ) := (lt_div_iff₀ (by positivity)).mp hM_gt
      have h2 : 2 * (b + 1) < Real.log n * c := (div_lt_iff₀ hc).mp hLc
      nlinarith
    have hkM : k n + 1 ≤ M n := by
      have hlt : ((k n + 1 : ℕ) : ℝ) < (M n : ℝ) := by push_cast; exact hM_gt_r
      exact Nat.le_of_lt (by exact_mod_cast hlt)
    exact ⟨hL2, hk1, hkM⟩
  have h_err_hi :
      Tendsto (fun n : ℕ ↦ Real.log ((Real.exp 1) ^ 2 * (M n : ℝ) ^ 2) / Real.log n)
        atTop (𝓝 0) := by
    have hbound : Tendsto (fun n : ℕ ↦
        (Real.log ((Real.exp 1) ^ 2 * c ^ 2) + 4 * Real.log (Real.log n)) / Real.log n)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.log ((Real.exp 1) ^ 2 * c ^ 2) / Real.log n)
          atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
      have h2 : Tendsto (fun n : ℕ ↦ 4 * (Real.log (Real.log n) / Real.log n)) atTop (𝓝 0) := by
        simpa using tendsto_log_log_div_log.const_mul 4
      simpa [add_div, mul_div_assoc] using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
    · filter_upwards [h_pos_ev] with n ⟨hL2, _, hkM⟩
      have hM1 : (1 : ℝ) ≤ (M n : ℝ) := by exact_mod_cast (show 1 ≤ M n by omega)
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hMsq : (1 : ℝ) ≤ (M n : ℝ) ^ 2 := by nlinarith
      have hesq : (1 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
      exact div_nonneg (Real.log_nonneg (by nlinarith)) (by linarith)
    · filter_upwards [h_pos_ev] with n ⟨hL2, _, hkM⟩
      have hL_pos : 0 < Real.log n := by linarith
      have hM_pos : 0 < (M n : ℝ) := by exact_mod_cast (show 0 < M n by omega)
      have hM_le : (M n : ℝ) ≤ c * (Real.log n) ^ 2 := Nat.floor_le (by positivity)
      have hle : (Real.exp 1) ^ 2 * (M n : ℝ) ^ 2 ≤
          (Real.exp 1) ^ 2 * c ^ 2 * (Real.log n) ^ 4 := by
        have hsq : (M n : ℝ) ^ 2 ≤ (c * (Real.log n) ^ 2) ^ 2 :=
          pow_le_pow_left₀ hM_pos.le hM_le 2
        have hsq_eq : (c * (Real.log n) ^ 2) ^ 2 = c ^ 2 * (Real.log n) ^ 4 := by ring
        nlinarith [sq_pos_of_pos (Real.exp_pos 1)]
      have hlog_le : Real.log ((Real.exp 1) ^ 2 * (M n : ℝ) ^ 2) ≤
          Real.log ((Real.exp 1) ^ 2 * c ^ 2) + 4 * Real.log (Real.log n) := by
        calc
          Real.log ((Real.exp 1) ^ 2 * (M n : ℝ) ^ 2)
            ≤ Real.log ((Real.exp 1) ^ 2 * c ^ 2 * (Real.log n) ^ 4) :=
              Real.log_le_log (by positivity) hle
          _ = Real.log ((Real.exp 1) ^ 2 * c ^ 2) + 4 * Real.log (Real.log n) := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
      exact div_le_div_of_nonneg_right hlog_le hL_pos.le
  have h_err_lo :
      Tendsto (fun n : ℕ ↦ -Real.log (Real.exp 1 * (M n : ℝ)) / Real.log n) atTop (𝓝 0) := by
    have hbound : Tendsto (fun n : ℕ ↦
        (-(Real.log (Real.exp 1 * c) + 2 * Real.log (Real.log n))) / Real.log n)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.log (Real.exp 1 * c) / Real.log n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog
      have h2 : Tendsto (fun n : ℕ ↦ 2 * (Real.log (Real.log n) / Real.log n)) atTop (𝓝 0) := by
        simpa using tendsto_log_log_div_log.const_mul 2
      have hsum : Tendsto (fun n : ℕ ↦
          (Real.log (Real.exp 1 * c) + 2 * Real.log (Real.log n)) / Real.log n) atTop (𝓝 0) := by
        simpa [add_div, mul_div_assoc] using h1.add h2
      simpa using hsum.neg.congr fun _ ↦ by ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbound tendsto_const_nhds ?_ ?_
    · filter_upwards [h_pos_ev] with n ⟨hL2, _, hkM⟩
      have hL_pos : 0 < Real.log n := by linarith
      have hM_pos : 0 < (M n : ℝ) := by exact_mod_cast (show 0 < M n by omega)
      have hM_le : (M n : ℝ) ≤ c * (Real.log n) ^ 2 := Nat.floor_le (by positivity)
      have hle : Real.exp 1 * (M n : ℝ) ≤ Real.exp 1 * c * (Real.log n) ^ 2 := by
        nlinarith [Real.exp_pos 1]
      have hlog_le : Real.log (Real.exp 1 * (M n : ℝ)) ≤
          Real.log (Real.exp 1 * c) + 2 * Real.log (Real.log n) := by
        calc
          Real.log (Real.exp 1 * (M n : ℝ)) ≤ Real.log (Real.exp 1 * c * (Real.log n) ^ 2) :=
            Real.log_le_log (by positivity) hle
          _ = Real.log (Real.exp 1 * c) + 2 * Real.log (Real.log n) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
      exact div_le_div_of_nonneg_right (neg_le_neg hlog_le) hL_pos.le
    · filter_upwards [h_pos_ev] with n ⟨hL2, _, hkM⟩
      have hM1 : (1 : ℝ) ≤ (M n : ℝ) := by exact_mod_cast (show 1 ≤ M n by omega)
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.log_nonneg (by nlinarith))) (by linarith)
  have h_main :
      Tendsto (fun n : ℕ ↦
        ((k n : ℝ) * Real.log ((1 / 2) * Real.log n) -
          Real.log (binomMainTerm (M n) (k n))) / Real.log n)
        atTop (𝓝 (b * Real.log (b / (2 * c)) - b)) := by
    have hratio_lim :
        Tendsto (fun n : ℕ ↦ ((1 / 2) * Real.log n * (k n : ℝ)) / (M n : ℝ))
          atTop (𝓝 (b / (2 * c))) := by
      have heq : ∀ᶠ n : ℕ in atTop,
          ((1 / 2) * Real.log n * (k n : ℝ)) / (M n : ℝ) =
            (1 / 2) * ((k n : ℝ) / Real.log n) / ((M n : ℝ) / (Real.log n) ^ 2) := by
        filter_upwards [h_pos_ev] with n ⟨hL2, _, _⟩
        have hL_ne : Real.log n ≠ 0 := by linarith
        field_simp
      refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
      have hlim : (1 / 2) * b / c = b / (2 * c) := by ring
      rw [← hlim]
      exact ((hk_lim.const_mul (1 / 2)).div hM_lim hc.ne')
    have hlog_ratio :
        Tendsto (fun n : ℕ ↦ Real.log (((1 / 2) * Real.log n * (k n : ℝ)) / (M n : ℝ)))
          atTop (𝓝 (Real.log (b / (2 * c)))) :=
      (Real.continuousAt_log (by positivity)).tendsto.comp hratio_lim
    have hkm_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (M n : ℝ)) atTop (𝓝 0) := by
      have heq : ∀ᶠ n : ℕ in atTop,
          (k n : ℝ) / (M n : ℝ) =
            ((k n : ℝ) / Real.log n) / ((M n : ℝ) / (Real.log n) ^ 2) * ((1 : ℝ) / Real.log n) := by
        filter_upwards [h_pos_ev] with n ⟨hL2, _, _⟩
        have hL_ne : Real.log n ≠ 0 := by linarith
        field_simp
      refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
      have hinv0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog
      simpa using (hk_lim.div hM_lim hc.ne').mul hinv0
    have h1m_lim : Tendsto (fun n : ℕ ↦ ((M n : ℝ) - (k n : ℝ)) / (M n : ℝ)) atTop (𝓝 1) := by
      have heq : ∀ᶠ n : ℕ in atTop,
          ((M n : ℝ) - (k n : ℝ)) / (M n : ℝ) = 1 - (k n : ℝ) / (M n : ℝ) := by
        filter_upwards [h_pos_ev] with n ⟨_, _, hkM⟩
        have hM_ne : (M n : ℝ) ≠ 0 := by exact_mod_cast (show M n ≠ 0 by omega)
        rw [sub_div, div_self hM_ne]
      refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
      simpa using tendsto_const_nhds.sub hkm_lim
    have hslope_lim :
        Tendsto (fun n : ℕ ↦ ((M n : ℝ) / (k n : ℝ)) * Real.log (1 - (k n : ℝ) / (M n : ℝ)))
          atTop (𝓝 (-1)) := by
      let u : ℕ → ℝ := fun n ↦ -((k n : ℝ) / (M n : ℝ))
      have hu_lim : Tendsto u atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa [u] using hkm_lim.neg, ?_⟩
        filter_upwards [h_pos_ev] with n ⟨_, hk1, hkM⟩
        have hk_pos : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast (show 0 < k n by omega)
        have hM_pos : (0 : ℝ) < (M n : ℝ) := by exact_mod_cast (show 0 < M n by omega)
        simp only [u, Set.mem_compl_iff, Set.mem_singleton_iff, neg_eq_zero]
        exact (div_pos hk_pos hM_pos).ne'
      have heq : ∀ᶠ n : ℕ in atTop,
          ((M n : ℝ) / (k n : ℝ)) * Real.log (1 - (k n : ℝ) / (M n : ℝ)) =
            -(Real.log (1 + u n) / u n) := by
        filter_upwards [h_pos_ev] with n ⟨_, hk1, hkM⟩
        have hk_ne : (k n : ℝ) ≠ 0 := by exact_mod_cast (show k n ≠ 0 by omega)
        have hM_ne : (M n : ℝ) ≠ 0 := by exact_mod_cast (show M n ≠ 0 by omega)
        simp only [u, sub_eq_add_neg]
        field_simp
      refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
      simpa using (tendsto_log_one_add_div.comp hu_lim).neg
    have hsplit : ∀ᶠ n : ℕ in atTop,
        ((k n : ℝ) * Real.log ((1 / 2) * Real.log n) -
          Real.log (binomMainTerm (M n) (k n))) / Real.log n =
        ((k n : ℝ) / Real.log n) * Real.log (((1 / 2) * Real.log n * (k n : ℝ)) / (M n : ℝ)) +
          (((M n : ℝ) - (k n : ℝ)) / (M n : ℝ)) *
            (((M n : ℝ) / (k n : ℝ)) * Real.log (1 - (k n : ℝ) / (M n : ℝ))) *
            ((k n : ℝ) / Real.log n) := by
      filter_upwards [h_pos_ev] with n ⟨hL2, hk1, hkM⟩
      have hL_pos : 0 < Real.log n := by linarith
      have hk_pos : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast (show 0 < k n by omega)
      have hM_pos : (0 : ℝ) < (M n : ℝ) := by exact_mod_cast (show 0 < M n by omega)
      have hsub : ((M n - k n : ℕ) : ℝ) = (M n : ℝ) - (k n : ℝ) :=
        Nat.cast_sub (Nat.le_of_lt hkM)
      rw [log_binomMainTerm_eq hk1 hkM, hsub,
        Real.log_div (by positivity) hM_pos.ne', Real.log_mul (by positivity) hk_pos.ne',
        Real.log_div hM_pos.ne' hk_pos.ne']
      field_simp
      ring
    refine Tendsto.congr' (hsplit.mono fun _ h ↦ h.symm) ?_
    have htot := (hk_lim.mul hlog_ratio).add ((h1m_lim.mul hslope_lim).mul hk_lim)
    have hlim_eq : b * Real.log (b / (2 * c)) + 1 * (-1) * b = b * Real.log (b / (2 * c)) - b := by
      ring
    rwa [hlim_eq] at htot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using h_main.add h_err_lo) (by simpa using h_main.add h_err_hi) ?_ ?_
  · filter_upwards [h_pos_ev] with n ⟨hL2, hk1, hkM⟩
    have hL_pos : 0 < Real.log n := by linarith
    have hchoose_pos : (0 : ℝ) < ((M n).choose (k n) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_of_lt hkM)
    have hbin_pos : 0 < binomMainTerm (M n) (k n) := binomMainTerm_pos hk1 hkM
    have hM_pos : (0 : ℝ) < (M n : ℝ) := by exact_mod_cast (show 0 < M n by omega)
    obtain ⟨_, hhi⟩ := choose_bounds_of_pos hk1 hkM
    have hlog_le : Real.log ((M n).choose (k n) : ℝ) ≤
        Real.log (binomMainTerm (M n) (k n)) + Real.log (Real.exp 1 * (M n : ℝ)) := by
      calc
        Real.log ((M n).choose (k n) : ℝ)
          ≤ Real.log (Real.exp 1 * (M n : ℝ) * binomMainTerm (M n) (k n)) :=
            Real.log_le_log hchoose_pos hhi
        _ = Real.log (binomMainTerm (M n) (k n)) + Real.log (Real.exp 1 * (M n : ℝ)) := by
            rw [Real.log_mul (by positivity) hbin_pos.ne', add_comm]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hL_pos.le
  · filter_upwards [h_pos_ev] with n ⟨hL2, hk1, hkM⟩
    have hL_pos : 0 < Real.log n := by linarith
    have hchoose_pos : (0 : ℝ) < ((M n).choose (k n) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_of_lt hkM)
    have hbin_pos : 0 < binomMainTerm (M n) (k n) := binomMainTerm_pos hk1 hkM
    have hM_pos : (0 : ℝ) < (M n : ℝ) := by exact_mod_cast (show 0 < M n by omega)
    obtain ⟨hlo, _⟩ := choose_bounds_of_pos hk1 hkM
    have hlog_ge :
        Real.log (binomMainTerm (M n) (k n)) - Real.log ((Real.exp 1) ^ 2 * (M n : ℝ) ^ 2) ≤
          Real.log ((M n).choose (k n) : ℝ) := by
      calc
        Real.log (binomMainTerm (M n) (k n)) - Real.log ((Real.exp 1) ^ 2 * (M n : ℝ) ^ 2)
          = Real.log (1 / ((Real.exp 1) ^ 2 * (M n : ℝ) ^ 2) * binomMainTerm (M n) (k n)) := by
            rw [Real.log_mul (by positivity) hbin_pos.ne', one_div, Real.log_inv, sub_eq_add_neg,
              add_comm]
        _ ≤ Real.log ((M n).choose (k n) : ℝ) := Real.log_le_log (by positivity) hlo
    have hnum :
        ((⌊b * Real.log n⌋₊ : ℝ) * Real.log ((1 / 2) * Real.log n) -
            Real.log (((⌊c * (Real.log n) ^ 2⌋₊).choose (⌊b * Real.log n⌋₊) : ℝ))) ≤
          ((k n : ℝ) * Real.log ((1 / 2) * Real.log n) -
            Real.log (binomMainTerm (M n) (k n))) +
            Real.log ((Real.exp 1) ^ 2 * (M n : ℝ) ^ 2) := by
      change ((k n : ℝ) * Real.log ((1 / 2) * Real.log n) -
            Real.log (((M n).choose (k n) : ℝ))) ≤ _
      linarith
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hL_pos.le
    simpa [one_div, ← Real.exp_nat_mul] using hnum

/-- If `f n > 0` eventually and `Real.log (f n) / Real.log n → L₀ < r`, then
`f n < (n : ℝ) ^ r` eventually. -/
theorem eventually_lt_rpow_of_tendsto_log_div {f : ℕ → ℝ} {L₀ r : ℝ}
    (hf : ∀ᶠ n : ℕ in atTop, 0 < f n)
    (ht : Tendsto (fun n : ℕ ↦ Real.log (f n) / Real.log n) atTop (𝓝 L₀)) (hr : L₀ < r) :
    ∀ᶠ n : ℕ in atTop, f n < (n : ℝ) ^ r := by
  have hlog := tendsto_log_nat_atTop
  filter_upwards [hf, hlog.eventually_gt_atTop 1, ht.eventually (gt_mem_nhds hr)] with
    n hfn hL1 hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    push Not at hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    simp [hn0, Real.log_zero] at hL1
    linarith
  have h1 : Real.log (f n) < Real.log ((n : ℝ) ^ r) := by
    rw [Real.log_rpow hn_pos]
    exact (div_lt_iff₀ (by linarith)).mp hlt
  exact (Real.log_lt_log_iff hfn (by positivity)).mp h1

/-- If `f n > 0` eventually and `Real.log (f n) / Real.log n → L₀` with `r < L₀`, then
`(n : ℝ) ^ r < f n` eventually. -/
theorem eventually_rpow_lt_of_tendsto_log_div {f : ℕ → ℝ} {L₀ r : ℝ}
    (hf : ∀ᶠ n : ℕ in atTop, 0 < f n)
    (ht : Tendsto (fun n : ℕ ↦ Real.log (f n) / Real.log n) atTop (𝓝 L₀)) (hr : r < L₀) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ r < f n := by
  have hlog := tendsto_log_nat_atTop
  filter_upwards [hf, hlog.eventually_gt_atTop 1, ht.eventually (lt_mem_nhds hr)] with
    n hfn hL1 hgt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    push Not at hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    simp [hn0, Real.log_zero] at hL1
    linarith
  have h1 : Real.log ((n : ℝ) ^ r) < Real.log (f n) := by
    rw [Real.log_rpow hn_pos]
    exact (lt_div_iff₀ (by linarith)).mp hgt
  exact (Real.log_lt_log_iff (by positivity) hfn).mp h1

/-- If `f n > 0` eventually and `Real.log (f n) / Real.log n → L₀ < 0`, then `f n < C` eventually
for any `C > 0`. -/
theorem eventually_lt_const_of_tendsto_log_div {f : ℕ → ℝ} {L₀ C : ℝ}
    (hf : ∀ᶠ n : ℕ in atTop, 0 < f n)
    (ht : Tendsto (fun n : ℕ ↦ Real.log (f n) / Real.log n) atTop (𝓝 L₀))
    (hL : L₀ < 0) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, f n < C := by
  have hrpow := eventually_lt_rpow_of_tendsto_log_div hf ht (show L₀ < L₀ / 2 by linarith)
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (L₀ / 2)) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_neg] using
      (tendsto_rpow_neg_atTop (show 0 < -(L₀ / 2) by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hrpow, hlim.eventually (gt_mem_nhds hC)] with n h1 h2
  exact h1.trans h2

/-- For `0 < x < 1`, we have `0 < 1 - x + x * Real.log x`. -/
theorem one_sub_add_mul_log_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < 1 - x + x * Real.log x := by
  set t : ℝ := Real.sqrt x
  have ht0 : 0 < t := Real.sqrt_pos.mpr hx0
  have htsq : t ^ 2 = x := Real.sq_sqrt hx0.le
  have ht1 : t < 1 := by nlinarith
  have hlog_inv : Real.log (1 / t) ≤ 1 / t - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hlog_x : 2 - 2 / t ≤ Real.log x := by
    have hx_eq : Real.log x = -2 * Real.log (1 / t) := by
      rw [← htsq, Real.log_pow, one_div, Real.log_inv]; ring
    have h2t : 2 * (1 / t) = 2 / t := by ring
    rw [hx_eq]
    linarith
  have hmul : x * (2 - 2 / t) = 2 * t ^ 2 - 2 * t := by rw [← htsq]; field_simp
  have hsq_pos : 0 < (1 - t) ^ 2 := sq_pos_of_pos (sub_pos.mpr ht1)
  have hmul_le : x * (2 - 2 / t) ≤ x * Real.log x := mul_le_mul_of_nonneg_left hlog_x hx0.le
  nlinarith

/-- For `0 < δ`, we have `0 < (1 + δ) * Real.log (1 + δ) - δ`. -/
theorem mul_log_sub_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < (1 + δ) * Real.log (1 + δ) - δ := by
  set s : ℝ := Real.sqrt (1 + δ)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs1 : 1 < s := by
    have : Real.sqrt 1 < Real.sqrt (1 + δ) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
    simpa using this
  have hssq : s ^ 2 = 1 + δ := Real.sq_sqrt (by linarith)
  have hlog_inv : Real.log (1 / s) ≤ 1 / s - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hlog_s : 2 - 2 / s ≤ Real.log (1 + δ) := by
    have h_eq : Real.log (1 + δ) = -2 * Real.log (1 / s) := by
      rw [← hssq, Real.log_pow, one_div, Real.log_inv]; ring
    have h2s : 2 * (1 / s) = 2 / s := by ring
    rw [h_eq]
    linarith
  have hmul : (1 + δ) * (2 - 2 / s) = 2 * s ^ 2 - 2 * s := by rw [← hssq]; field_simp
  have hsq_pos : 0 < (s - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hs1)
  have hmul_le : (1 + δ) * (2 - 2 / s) ≤ (1 + δ) * Real.log (1 + δ) :=
    mul_le_mul_of_nonneg_left hlog_s (by linarith)
  nlinarith

/-- Logarithmic asymptotic rate for the pairwise binomial moment comparison ratio at scales
`k₁ n = ⌊b₁ * Real.log n⌋₊`, `k₂ n = ⌊b₂ * Real.log n⌋₊`, and
`M n = ⌊c * (Real.log n) ^ 2⌋₊`. -/
theorem tendsto_choose_pair_ratio_log_div {b₁ b₂ c η : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc : 0 < c) (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    let k₁ : ℕ → ℕ := fun n ↦ ⌊b₁ * Real.log n⌋₊
    let k₂ : ℕ → ℕ := fun n ↦ ⌊b₂ * Real.log n⌋₊
    let M : ℕ → ℕ := fun n ↦ ⌊c * (Real.log n) ^ 2⌋₊
    Tendsto (fun n : ℕ ↦
      Real.log (((1 + 2 * η) ^ k₁ n / (1 - 2 * η) ^ k₂ n) *
        ((((1 / 2) * Real.log n) ^ k₁ n / ((M n).choose (k₁ n) : ℝ)) /
          (((1 / 2) * Real.log n) ^ k₂ n / ((M n).choose (k₂ n) : ℝ)))) / Real.log n)
      atTop
      (𝓝 (b₁ * Real.log (1 + 2 * η) - b₂ * Real.log (1 - 2 * η) +
        ((b₁ * Real.log (b₁ / (2 * c)) - b₁) - (b₂ * Real.log (b₂ / (2 * c)) - b₂)))) := by
  intro k₁ k₂ M
  have hη_sub : 0 < 1 - 2 * η := by linarith
  have hm₁ := tendsto_choose_log_ratio hb₁ hc
  have hm₂ := tendsto_choose_log_ratio hb₂ hc
  have hk₁_lim := (tendsto_floor_mul_log_div hb₁).mul_const (Real.log (1 + 2 * η))
  have hk₂_lim := (tendsto_floor_mul_log_div hb₂).mul_const (Real.log (1 - 2 * η))
  have hlog := tendsto_log_nat_atTop
  have hL_bound : ∀ᶠ n : ℕ in atTop,
      max (2 * (b₁ + 1) / c) (2 * (b₂ + 1) / c) < Real.log n := hlog.eventually_gt_atTop _
  have heq : ∀ᶠ n : ℕ in atTop,
      Real.log (((1 + 2 * η) ^ k₁ n / (1 - 2 * η) ^ k₂ n) *
        ((((1 / 2) * Real.log n) ^ k₁ n / ((M n).choose (k₁ n) : ℝ)) /
          (((1 / 2) * Real.log n) ^ k₂ n / ((M n).choose (k₂ n) : ℝ)))) / Real.log n =
      (((k₁ n : ℝ) / Real.log n) * Real.log (1 + 2 * η) -
        ((k₂ n : ℝ) / Real.log n) * Real.log (1 - 2 * η)) +
      (((k₁ n : ℝ) * Real.log ((1 / 2) * Real.log n) -
          Real.log (((M n).choose (k₁ n) : ℝ))) / Real.log n -
        ((k₂ n : ℝ) * Real.log ((1 / 2) * Real.log n) -
          Real.log (((M n).choose (k₂ n) : ℝ))) / Real.log n) := by
    filter_upwards [hlog.eventually_gt_atTop 2, hL_bound] with n hL2 hLb
    have hL_pos : 0 < Real.log n := by linarith
    have hk₁_le : k₁ n ≤ M n := by
      have h1 : (k₁ n : ℝ) ≤ b₁ * Real.log n := Nat.floor_le (by positivity)
      have h2 : 2 * (b₁ + 1) < Real.log n * c :=
        (div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_left _ _) hLb)
      exact Nat.le_floor (by nlinarith)
    have hk₂_le : k₂ n ≤ M n := by
      have h1 : (k₂ n : ℝ) ≤ b₂ * Real.log n := Nat.floor_le (by positivity)
      have h2 : 2 * (b₂ + 1) < Real.log n * c :=
        (div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_right _ _) hLb)
      exact Nat.le_floor (by nlinarith)
    have hc₁ : (0 : ℝ) < ((M n).choose (k₁ n) : ℝ) := by exact_mod_cast Nat.choose_pos hk₁_le
    have hc₂ : (0 : ℝ) < ((M n).choose (k₂ n) : ℝ) := by exact_mod_cast Nat.choose_pos hk₂_le
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) hc₁.ne',
      Real.log_div (by positivity) hc₂.ne',
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    field_simp
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  simpa [k₁, k₂, M] using (hk₁_lim.sub hk₂_lim).add (hm₁.sub hm₂)

end LogAsymptotics

end Papers.arxiv_2310_16657
