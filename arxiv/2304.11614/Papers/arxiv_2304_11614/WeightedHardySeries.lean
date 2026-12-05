module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Nguyen, "On Some Series Involving
   Harmonic and Skew-Harmonic Numbers", arXiv:2304.11614, https://arxiv.org/abs/2304.11614, DOI:
   https://doi.org/10.7153/jca-2023-22-03. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BarnesGValues
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Lemniscate

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Bernoulli

/-!
# Alternating Linearly Weighted Hardy Series and Exotic Special-Function Evaluations

This module formalizes the conditionally convergent alternating linearly weighted Hardy series of
`arXiv:2304.11614` (`\sum_{n=1}^\infty (-1)^n n (H_n - \log(n+x-1) - \gamma + \frac{x}{n}`
`- \frac{3}{2n})` for `x > 0`) in terms of the Barnes `G`-function and the Euler Gamma function,
together with Furdui's classical `x = 1` evaluation in terms of the Glaisher–Kinkelin constant,
the shifted-logarithm difference series, and the specializations at `x = 1 / 2` (involving
Catalan's constant and the lemniscate constant) and `x = 2 / 3` (involving Gieseking's constant
and the Glaisher–Kinkelin constant). All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_11614

open Filter Topology Finset PaperLib

/-! ### Finite Parity-Pairing, Harmonic, and Barnes `G` Summation Identities -/

private theorem sum_Icc_two_mul_pair (f : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 (2 * M), f n =
      ∑ j ∈ Finset.range M, (f (2 * j + 1) + f (2 * j + 2)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hstep : 2 * (M + 1) = 2 * M + 2 := by omega
    have hIcc : Finset.Icc 1 (2 * M + 2) =
        insert (2 * M + 2) (insert (2 * M + 1) (Finset.Icc 1 (2 * M))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm1 : 2 * M + 2 ∉ insert (2 * M + 1) (Finset.Icc 1 (2 * M)) := by simp
    have hnm2 : 2 * M + 1 ∉ Finset.Icc 1 (2 * M) := by simp
    rw [hstep, hIcc, Finset.sum_insert hnm1, Finset.sum_insert hnm2, ih, Finset.sum_range_succ]
    ring

private theorem sum_Icc_eq_even_add_mod (u : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, u n =
      (∑ n ∈ Finset.Icc 1 (2 * (N / 2)), u n) + ((N % 2 : ℕ) : ℝ) * u N := by
  rcases Nat.mod_two_eq_zero_or_one N with hmod | hmod
  · rw [show 2 * (N / 2) = N by omega, hmod]; simp
  · have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (2 * (N / 2))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : N ∉ Finset.Icc 1 (2 * (N / 2)) := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnm, hmod]; push_cast; ring

private theorem tendsto_sum_Icc_of_even {u : ℕ → ℝ} {L : ℝ}
    (heven : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 (2 * M), u n) atTop (𝓝 L))
    (hzero : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, u n) atTop (𝓝 L) := by
  have hdiv : Tendsto (fun N : ℕ ↦ N / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have hrem : Tendsto (fun N : ℕ ↦ ((N % 2 : ℕ) : ℝ) * u N) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hzero)
    have hmod_le : ((N % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : N % 2 ≤ 1)
    rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) hmod_le
  have hcomb := (heven.comp hdiv).add hrem
  rw [add_zero] at hcomb
  exact hcomb.congr fun N ↦ (sum_Icc_eq_even_add_mod u N).symm

private theorem harmonic_succ_real (n : ℕ) :
    (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) := by
  rw [harmonic_succ]; push_cast; ring

private theorem sum_Icc_two_mul_weighted_harmonic (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 (2 * M), (-1 : ℝ) ^ n * (n : ℝ) * (harmonic n : ℝ) =
      ((M : ℝ) + 1 / 2) * (harmonic (2 * M) : ℝ) - 1 / 4 * (harmonic M : ℝ) := by
  rw [sum_Icc_two_mul_pair]
  induction M with
  | zero => simp
  | succ M ih =>
    have hpow1 : (-1 : ℝ) ^ (2 * M + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have hpow2 : (-1 : ℝ) ^ (2 * M + 2) = 1 := by
      rw [show 2 * M + 2 = 2 * (M + 1) by omega, pow_mul]; norm_num
    have h2M2 : 2 * (M + 1) = 2 * M + 1 + 1 := by omega
    have h1 : ((2 * M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h3 : ((2 * M + 1 + 1 : ℕ) : ℝ) = 2 * ((M + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [Finset.sum_range_succ, ih, h2M2, hpow1, hpow2, harmonic_succ_real (2 * M + 1),
      harmonic_succ_real (2 * M), harmonic_succ_real M, h3]
    push_cast at h1 h2 ⊢; field_simp; ring

private theorem sum_range_log_add_eq_log_Gamma {y : ℝ} (hy : 0 < y) (M : ℕ) :
    ∑ j ∈ Finset.range M, Real.log (y + (j : ℝ)) =
      Real.log (Real.Gamma (y + (M : ℝ))) - Real.log (Real.Gamma y) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hyM : 0 < y + (M : ℝ) := by positivity
    have hgM : 0 < Real.Gamma (y + (M : ℝ)) := Real.Gamma_pos_of_pos hyM
    rw [Finset.sum_range_succ, ih, show y + ((M + 1 : ℕ) : ℝ) = y + (M : ℝ) + 1 by push_cast; ring,
      Real.Gamma_add_one hyM.ne', Real.log_mul hyM.ne' hgM.ne']; ring

private theorem sum_range_mul_log_add_eq_barnesG {y : ℝ} (hy : 0 < y) (M : ℕ) :
    ∑ j ∈ Finset.range M, (j : ℝ) * Real.log (y + (j : ℝ)) =
      (M : ℝ) * Real.log (Real.Gamma (y + (M : ℝ))) -
        Real.log (Real.barnesG (y + (M : ℝ) + 1)) +
        Real.log (Real.Gamma y) + Real.log (Real.barnesG y) := by
  induction M with
  | zero =>
    have hg : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy
    have hb : 0 < Real.barnesG y := Real.barnesG_pos hy
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, add_zero]
    rw [Real.barnesG_add_one hy.ne', Real.log_mul hg.ne' hb.ne']; ring
  | succ M ih =>
    have hyM : 0 < y + (M : ℝ) := by positivity
    have hyM1 : 0 < y + (M : ℝ) + 1 := by positivity
    have hgM : 0 < Real.Gamma (y + (M : ℝ)) := Real.Gamma_pos_of_pos hyM
    have hgM1 : 0 < Real.Gamma (y + (M : ℝ) + 1) := Real.Gamma_pos_of_pos hyM1
    have hbM1 : 0 < Real.barnesG (y + (M : ℝ) + 1) := Real.barnesG_pos hyM1
    have hcast1 : y + ((M + 1 : ℕ) : ℝ) = y + (M : ℝ) + 1 := by push_cast; ring
    have hgam_step : Real.log (Real.Gamma (y + (M : ℝ) + 1)) =
        Real.log (y + (M : ℝ)) + Real.log (Real.Gamma (y + (M : ℝ))) := by
      rw [Real.Gamma_add_one hyM.ne', Real.log_mul hyM.ne' hgM.ne']
    rw [Finset.sum_range_succ, ih, hcast1, Real.barnesG_add_one hyM1.ne',
      Real.log_mul hgM1.ne' hbM1.ne', hgam_step]
    push_cast; ring

private noncomputable def weightedHardyTerm (x : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (n : ℝ) *
    ((harmonic n : ℝ) - Real.log ((n : ℝ) + x - 1) -
      Real.eulerMascheroniConstant + x / (n : ℝ) - 3 / (2 * (n : ℝ)))

private theorem sum_Icc_two_mul_weightedHardyTerm {x : ℝ} (hx : 0 < x) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 (2 * M), weightedHardyTerm x n =
      ((M : ℝ) + 1 / 2) * (harmonic (2 * M) : ℝ) - 1 / 4 * (harmonic M : ℝ) -
        (M : ℝ) * Real.eulerMascheroniConstant - (M : ℝ) * Real.log 2 +
        (2 * (M : ℝ) + 1) * Real.log (Real.Gamma ((M : ℝ) + x / 2)) -
        2 * Real.log (Real.barnesG ((M : ℝ) + x / 2 + 1)) -
        (2 * (M : ℝ) + 2) * Real.log (Real.Gamma ((M : ℝ) + (x + 1) / 2)) +
        2 * Real.log (Real.barnesG ((M : ℝ) + (x + 1) / 2 + 1)) +
        2 * Real.log (Real.barnesG (x / 2)) -
        2 * Real.log (Real.barnesG ((x + 1) / 2)) +
        Real.log (Real.Gamma (x / 2)) := by
  set y0 : ℝ := x / 2
  set y1 : ℝ := (x + 1) / 2
  have hy0 : 0 < y0 := by positivity
  have hy1 : 0 < y1 := by positivity
  have hsplit : ∑ n ∈ Finset.Icc 1 (2 * M), weightedHardyTerm x n =
      (∑ n ∈ Finset.Icc 1 (2 * M), (-1 : ℝ) ^ n * (n : ℝ) * (harmonic n : ℝ)) +
        ∑ j ∈ Finset.range M,
          (-Real.eulerMascheroniConstant - Real.log 2 +
            2 * ((j : ℝ) * Real.log (y0 + (j : ℝ))) + Real.log (y0 + (j : ℝ)) -
            2 * ((j : ℝ) * Real.log (y1 + (j : ℝ))) - 2 * Real.log (y1 + (j : ℝ))) := by
    rw [sum_Icc_two_mul_pair (weightedHardyTerm x) M,
      sum_Icc_two_mul_pair (fun n ↦ (-1 : ℝ) ^ n * (n : ℝ) * (harmonic n : ℝ)) M,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow1 : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have hpow2 : (-1 : ℝ) ^ (2 * j + 2) = 1 := by
      rw [show 2 * j + 2 = 2 * (j + 1) by omega, pow_mul]; norm_num
    have hn1 : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hn2 : ((2 * j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hy0j : 0 < y0 + (j : ℝ) := by positivity
    have hy1j : 0 < y1 + (j : ℝ) := by positivity
    have hlog1 : Real.log (((2 * j + 1 : ℕ) : ℝ) + x - 1) =
        Real.log 2 + Real.log (y0 + (j : ℝ)) := by
      rw [show ((2 * j + 1 : ℕ) : ℝ) + x - 1 = 2 * (y0 + (j : ℝ)) by dsimp [y0]; push_cast; ring,
        Real.log_mul two_ne_zero hy0j.ne']
    have hlog2 : Real.log (((2 * j + 2 : ℕ) : ℝ) + x - 1) =
        Real.log 2 + Real.log (y1 + (j : ℝ)) := by
      rw [show ((2 * j + 2 : ℕ) : ℝ) + x - 1 = 2 * (y1 + (j : ℝ)) by dsimp [y1]; push_cast; ring,
        Real.log_mul two_ne_zero hy1j.ne']
    simp only [weightedHardyTerm, hpow1, hpow2, hlog1, hlog2]
    field_simp [hn1, hn2]; push_cast; ring
  rw [hsplit, sum_Icc_two_mul_weighted_harmonic]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, sum_range_mul_log_add_eq_barnesG hy0 M,
    sum_range_log_add_eq_log_Gamma hy0 M, sum_range_mul_log_add_eq_barnesG hy1 M,
    sum_range_log_add_eq_log_Gamma hy1 M]
  rw [show y0 + (M : ℝ) = (M : ℝ) + x / 2 by dsimp [y0]; ring,
    show y1 + (M : ℝ) = (M : ℝ) + (x + 1) / 2 by dsimp [y1]; ring]
  dsimp [y0, y1]; ring

/-! ### Taylor Logarithm Bounds, Euler–Maclaurin Remainder, and Stirling–Binet Asymptotic -/

private theorem abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hlt : |-u| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hlt 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one,
    sub_neg_eq_add, abs_neg] at h
  rw [show -u + Real.log (1 + u) = Real.log (1 + u) - u by ring, sq_abs] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg u]

private theorem abs_log_one_add_sub_quad_le {u : ℝ} (hu : |u| < 1) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ |u| ^ 3 / (1 - |u|) := by
  have hlt : |-u| < 1 := by rwa [abs_neg]
  have h := Real.abs_log_sub_add_sum_range_le hlt 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    Nat.cast_one, pow_one, div_one, sub_neg_eq_add, abs_neg] at h
  rwa [show -u + (-u) ^ 2 / (1 + 1) + Real.log (1 + u) =
      Real.log (1 + u) - (u - u ^ 2 / 2) by ring] at h

private noncomputable def eulerMaclaurinRem (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant - 1 / (2 * (n : ℝ))

private theorem abs_eulerMaclaurinRem_sub_succ_le {m : ℕ} (hm : 2 ≤ m) :
    |eulerMaclaurinRem m - eulerMaclaurinRem (m + 1)| ≤
      1 / ((m : ℝ) - 1) ^ 2 - 1 / (m : ℝ) ^ 2 := by
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hm_pos : 0 < (m : ℝ) := by linarith
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hlog_step : Real.log ((m + 1 : ℕ) : ℝ) =
      Real.log (m : ℝ) + Real.log (1 + 1 / (m : ℝ)) := by
    rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) * (1 + 1 / (m : ℝ)) by push_cast; field_simp,
      Real.log_mul hm_pos.ne' (by positivity)]
  have hdecomp : eulerMaclaurinRem m - eulerMaclaurinRem (m + 1) =
      (Real.log (1 + 1 / (m : ℝ)) - (1 / (m : ℝ) - (1 / (m : ℝ)) ^ 2 / 2)) -
        1 / (2 * (m : ℝ) ^ 2 * ((m : ℝ) + 1)) := by
    rw [eulerMaclaurinRem, eulerMaclaurinRem, harmonic_succ_real, hlog_step]
    push_cast; field_simp; ring
  have habs_lt : |1 / (m : ℝ)| < 1 := by
    rw [abs_of_pos (by positivity)]; linarith [one_div_le_one_div_of_le zero_lt_two hm_ge2]
  have htaylor := abs_log_one_add_sub_quad_le habs_lt
  rw [abs_of_pos (one_div_pos.mpr hm_pos),
    show (1 / (m : ℝ)) ^ 3 / (1 - 1 / (m : ℝ)) = 1 / ((m : ℝ) ^ 2 * ((m : ℝ) - 1)) by
      rw [one_div_pow]; field_simp] at htaylor
  have hpos_term : 0 < 1 / (2 * (m : ℝ) ^ 2 * ((m : ℝ) + 1)) := by positivity
  have hsub := norm_sub_le
    (Real.log (1 + 1 / (m : ℝ)) - (1 / (m : ℝ) - (1 / (m : ℝ)) ^ 2 / 2))
    (1 / (2 * (m : ℝ) ^ 2 * ((m : ℝ) + 1)))
  rw [ ← hdecomp, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hpos_term] at hsub
  have hgap : 0 ≤ (1 / ((m : ℝ) - 1) ^ 2 - 1 / (m : ℝ) ^ 2) -
      (1 / ((m : ℝ) ^ 2 * ((m : ℝ) - 1)) + 1 / (2 * (m : ℝ) ^ 2 * ((m : ℝ) + 1))) := by
    rw [show (1 / ((m : ℝ) - 1) ^ 2 - 1 / (m : ℝ) ^ 2) -
        (1 / ((m : ℝ) ^ 2 * ((m : ℝ) - 1)) + 1 / (2 * (m : ℝ) ^ 2 * ((m : ℝ) + 1))) =
        ((m : ℝ) ^ 2 + 4 * (m : ℝ) - 1) /
          (2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 * ((m : ℝ) + 1)) by field_simp [hm1_pos.ne']; ring]
    exact div_nonneg (by nlinarith) (by positivity)
  linarith

private theorem abs_eulerMaclaurinRem_sub_add_le {n : ℕ} (hn : 2 ≤ n) (K : ℕ) :
    |eulerMaclaurinRem n - eulerMaclaurinRem (n + K)| ≤
      1 / ((n : ℝ) - 1) ^ 2 - 1 / (((n + K : ℕ) : ℝ) - 1) ^ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : eulerMaclaurinRem n - eulerMaclaurinRem (n + (K + 1)) =
        (eulerMaclaurinRem n - eulerMaclaurinRem (n + K)) +
          (eulerMaclaurinRem (n + K) - eulerMaclaurinRem (n + K + 1)) := by
      rw [show n + (K + 1) = n + K + 1 by omega]; ring
    have hstep := abs_eulerMaclaurinRem_sub_succ_le (m := n + K) (by omega)
    calc
      |eulerMaclaurinRem n - eulerMaclaurinRem (n + (K + 1))|
        ≤ |eulerMaclaurinRem n - eulerMaclaurinRem (n + K)| +
            |eulerMaclaurinRem (n + K) - eulerMaclaurinRem (n + K + 1)| := by
          rw [hsplit]; exact abs_add_le _ _
      _ ≤ (1 / ((n : ℝ) - 1) ^ 2 - 1 / (((n + K : ℕ) : ℝ) - 1) ^ 2) +
            (1 / (((n + K : ℕ) : ℝ) - 1) ^ 2 - 1 / ((n + K : ℕ) : ℝ) ^ 2) := add_le_add ih hstep
      _ = 1 / ((n : ℝ) - 1) ^ 2 - 1 / (((n + (K + 1) : ℕ) : ℝ) - 1) ^ 2 := by
          rw [show (((n + (K + 1) : ℕ) : ℝ) - 1) = ((n + K : ℕ) : ℝ) by push_cast; ring]; ring

private theorem tendsto_eulerMaclaurinRem : Tendsto eulerMaclaurinRem atTop (𝓝 0) := by
  have ht1 : Tendsto (fun n : ℕ ↦
      (harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant) atTop (𝓝 0) := by
    simpa using Real.tendsto_harmonic_sub_log.sub_const Real.eulerMascheroniConstant
  have ht2 : Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) atTop (𝓝 0) := by
    simpa only [div_div] using tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)
  have hsub := ht1.sub ht2; rwa [sub_zero] at hsub

private theorem abs_eulerMaclaurinRem_le {n : ℕ} (hn : 2 ≤ n) :
    |eulerMaclaurinRem n| ≤ 1 / ((n : ℝ) - 1) ^ 2 := by
  have hshift : Tendsto (fun K : ℕ ↦ eulerMaclaurinRem (n + K)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_comm] using
      tendsto_eulerMaclaurinRem.comp (tendsto_add_atTop_nat n)
  have ht : Tendsto (fun K : ℕ ↦ |eulerMaclaurinRem n - eulerMaclaurinRem (n + K)|)
      atTop (𝓝 |eulerMaclaurinRem n|) := by simpa using (tendsto_const_nhds.sub hshift).abs
  refine le_of_tendsto ht (Filter.Eventually.of_forall fun K ↦ ?_)
  linarith [abs_eulerMaclaurinRem_sub_add_le hn K,
    (by positivity : 0 ≤ 1 / (((n + K : ℕ) : ℝ) - 1) ^ 2)]

private theorem tendsto_nat_mul_eulerMaclaurinRem :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * eulerMaclaurinRem n) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat 4)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hn_pos]
  calc
    (n : ℝ) * |eulerMaclaurinRem n|
      ≤ (n : ℝ) * (1 / ((n : ℝ) - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (abs_eulerMaclaurinRem_le hn) hn_pos.le
    _ ≤ (n : ℝ) * (1 / ((n : ℝ) / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by positivity) (by nlinarith)) hn_pos.le
    _ = 4 / (n : ℝ) := by field_simp; ring

private theorem log_nat_add_sub_one {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + x - 1) = Real.log (n : ℝ) + Real.log (1 + (x - 1) / (n : ℝ)) := by
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hnx_pos : 0 < (n : ℝ) + x - 1 := by linarith [(Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n)]
  have h1_pos : 0 < 1 + (x - 1) / (n : ℝ) := by
    rw [show 1 + (x - 1) / (n : ℝ) = ((n : ℝ) + x - 1) / (n : ℝ) by field_simp; ring]; positivity
  rw [show (n : ℝ) + x - 1 = (n : ℝ) * (1 + (x - 1) / (n : ℝ)) by field_simp; ring,
    Real.log_mul hn_pos.ne' h1_pos.ne']

private theorem tendsto_weightedHardyTerm_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (weightedHardyTerm x) atTop (𝓝 0) := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * |x - 1|)
  have hrem_log : Tendsto (fun n : ℕ ↦ (n : ℝ) *
      (Real.log (1 + (x - 1) / (n : ℝ)) - (x - 1) / (n : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (2 * (x - 1) ^ 2))
    filter_upwards [eventually_ge_atTop (max 1 N0)] with n hn
    have hn1 : 1 ≤ n := (le_max_left 1 N0).trans hn
    have hn_pos : 0 < (n : ℝ) := by positivity
    have hn_gt : 2 * |x - 1| < (n : ℝ) :=
      hN0.trans_le (Nat.cast_le.mpr ((le_max_right 1 N0).trans hn))
    have hu : |(x - 1) / (n : ℝ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hn_pos]
    calc
      (n : ℝ) * |Real.log (1 + (x - 1) / (n : ℝ)) - (x - 1) / (n : ℝ)|
        ≤ (n : ℝ) * (2 * ((x - 1) / (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (abs_log_one_add_sub_le hu) hn_pos.le
      _ = 2 * (x - 1) ^ 2 / (n : ℝ) := by field_simp
  have hnorm : Tendsto (fun n : ℕ ↦ ‖(n : ℝ) * eulerMaclaurinRem n -
      (n : ℝ) * (Real.log (1 + (x - 1) / (n : ℝ)) - (x - 1) / (n : ℝ))‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (by simpa using tendsto_nat_mul_eulerMaclaurinRem.sub hrem_log)
  refine squeeze_zero_norm' ?_ hnorm
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hid : ((harmonic n : ℝ) - Real.log ((n : ℝ) + x - 1) -
      Real.eulerMascheroniConstant + x / (n : ℝ) - 3 / (2 * (n : ℝ))) =
      eulerMaclaurinRem n - (Real.log (1 + (x - 1) / (n : ℝ)) - (x - 1) / (n : ℝ)) := by
    rw [eulerMaclaurinRem, log_nat_add_sub_one hx hn]; field_simp; ring
  rw [weightedHardyTerm, hid, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul,
    abs_neg_one_pow, one_mul, mul_sub]

private noncomputable def logGammaAsymp (z a : ℝ) : ℝ :=
  (z + a - 1 / 2) * Real.log z - z + Real.log (2 * Real.pi) / 2 +
    (a ^ 2 / 2 - a / 2 + 1 / 12) / z

private noncomputable def logBarnesGAddOneAsymp (z a : ℝ) : ℝ :=
  z ^ 2 / 2 * Real.log z - 3 / 4 * z ^ 2 +
    (a * Real.log z - a + Real.log (2 * Real.pi) / 2) * z +
    (a ^ 2 / 2 - 1 / 12) * Real.log z +
    (Real.zetaPrimeNegOne + a * Real.log (2 * Real.pi) / 2)

private theorem exists_abs_log_Gamma_add_sub_le (a : ℝ) :
    ∃ C : ℝ, ∀ᶠ z : ℝ in atTop,
      |Real.log (Real.Gamma (z + a)) - logGammaAsymp z a| ≤ C / z ^ 2 := by
  let B4 : ℝ := |(bernoulli 4 : ℝ)|
  refine ⟨4 * |a| ^ 3 + |a| ^ 3 / 2 + a ^ 2 / 4 + 2 * B4 / 3 + |a| / 6, ?_⟩
  filter_upwards [eventually_ge_atTop (max 4 (2 * |a| + 2))] with z hz
  have hz4 : 4 ≤ z := (le_max_left _ _).trans hz
  have hza_ge : 2 * |a| + 2 ≤ z := (le_max_right _ _).trans hz
  have hz_pos : 0 < z := by linarith
  have hza_half : z / 2 ≤ z + a := by linarith [neg_le_abs a]
  have hza_pos : 0 < z + a := by linarith
  have hu : |a / z| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hz_pos, div_le_iff₀ hz_pos]; linarith
  have hstirl := Real.abs_log_Gamma_sub_stirling_sum_le hza_pos 1
  simp only [Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, zero_add, mul_zero, mul_one,
    Nat.reduceAdd, Nat.reduceMul, pow_one, bernoulli_two, Rat.cast_inv, Rat.cast_ofNat] at hstirl
  have hstirl' : |Real.log (Real.Gamma (z + a)) -
      ((z + a - 1 / 2) * Real.log (z + a) - (z + a) + Real.log (2 * Real.pi) / 2 +
        1 / (12 * (z + a)))| ≤ (2 * B4 / 3) / z ^ 2 := by
    rw [show (6 : ℝ)⁻¹ / (2 * (z + a)) = 1 / (12 * (z + a)) by field_simp; ring,
      show |(bernoulli 4 : ℝ)| / (2 * (1 + 1) * (2 + 1) * (z + a) ^ 3) =
        B4 / (12 * (z + a) ^ 3) by dsimp [B4]; ring] at hstirl
    refine hstirl.trans ?_
    have hpow : (z / 2) ^ 3 ≤ (z + a) ^ 3 := by gcongr
    calc
      B4 / (12 * (z + a) ^ 3)
        ≤ B4 / (12 * (z / 2) ^ 3) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
      _ = (2 * B4 / 3) / z ^ 3 := by ring
      _ ≤ (2 * B4 / 3) / z ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hlog_div : Real.log (z + a) - Real.log z = Real.log (1 + a / z) := by
    rw [← Real.log_div hza_pos.ne' hz_pos.ne']; congr 1; field_simp
  have hlin_abs : |z + a - 1 / 2| ≤ 2 * z := by
    rw [abs_le]; constructor <;> linarith [neg_le_abs a, le_abs_self a]
  have hquad : |Real.log (1 + a / z) - (a / z - (a / z) ^ 2 / 2)| ≤ 2 * |a / z| ^ 3 := by
    refine (abs_log_one_add_sub_quad_le (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (abs_nonneg (a / z)) 3]
  have hrem_taylor : |(z + a - 1 / 2) *
      (Real.log (1 + a / z) - (a / z - (a / z) ^ 2 / 2))| ≤ (4 * |a| ^ 3) / z ^ 2 := by
    rw [abs_mul]
    calc
      |z + a - 1 / 2| * |Real.log (1 + a / z) - (a / z - (a / z) ^ 2 / 2)|
        ≤ (2 * z) * (2 * |a / z| ^ 3) := mul_le_mul hlin_abs hquad (abs_nonneg _) (by positivity)
      _ = (4 * |a| ^ 3) / z ^ 2 := by rw [abs_div, abs_of_pos hz_pos, div_pow]; field_simp; ring
  have hrat_poly : |(z + a - 1 / 2) * (a / z - (a / z) ^ 2 / 2) - a -
      (a ^ 2 / 2 - a / 2) / z| ≤ (|a| ^ 3 / 2 + a ^ 2 / 4) / z ^ 2 := by
    rw [show (z + a - 1 / 2) * (a / z - (a / z) ^ 2 / 2) - a - (a ^ 2 / 2 - a / 2) / z =
        (-a ^ 3 / 2 + a ^ 2 / 4) / z ^ 2 by field_simp; ring,
      abs_div, abs_of_pos (by positivity : 0 < z ^ 2)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have htri := abs_add_le (-a ^ 3 / 2) (a ^ 2 / 4)
    have h1 : |-a ^ 3 / 2| = |a| ^ 3 / 2 := by
      rw [neg_div, abs_neg, abs_div, abs_pow, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have h2 : |a ^ 2 / 4| = a ^ 2 / 4 := abs_of_nonneg (by positivity)
    linarith
  have hinv_diff : |1 / (12 * (z + a)) - 1 / (12 * z)| ≤ (|a| / 6) / z ^ 2 := by
    rw [show 1 / (12 * (z + a)) - 1 / (12 * z) = -a / (12 * z * (z + a)) by field_simp; ring,
      abs_div, abs_neg, abs_of_pos (by positivity : 0 < 12 * z * (z + a))]
    calc
      |a| / (12 * z * (z + a))
        ≤ |a| / (12 * z * (z / 2)) := div_le_div_of_nonneg_left (abs_nonneg a) (by positivity)
            (mul_le_mul_of_nonneg_left hza_half (by positivity))
      _ = (|a| / 6) / z ^ 2 := by ring
  rw [show Real.log (Real.Gamma (z + a)) - logGammaAsymp z a =
      (Real.log (Real.Gamma (z + a)) - ((z + a - 1 / 2) * Real.log (z + a) - (z + a) +
        Real.log (2 * Real.pi) / 2 + 1 / (12 * (z + a)))) +
      (z + a - 1 / 2) * (Real.log (1 + a / z) - (a / z - (a / z) ^ 2 / 2)) +
      ((z + a - 1 / 2) * (a / z - (a / z) ^ 2 / 2) - a - (a ^ 2 / 2 - a / 2) / z) +
      (1 / (12 * (z + a)) - 1 / (12 * z)) by rw [logGammaAsymp, ← hlog_div]; field_simp; ring]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hstirl' hrem_taylor)) hrat_poly))
      hinv_diff)).trans_eq (by ring)

private theorem tendsto_linear_mul_log_Gamma_add_sub (a c : ℝ) :
    Tendsto (fun M : ℕ ↦ (2 * (M : ℝ) + c) *
      (Real.log (Real.Gamma ((M : ℝ) + a)) - logGammaAsymp (M : ℝ) a)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_abs_log_Gamma_add_sub_le a
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat ((2 + |c|) * |C|))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hC, eventually_ge_atTop 1] with M hM hM1
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
  have hlin : |2 * (M : ℝ) + c| ≤ (2 + |c|) * (M : ℝ) := by
    have htri := abs_add_le (2 * (M : ℝ)) c
    rw [abs_of_pos (by positivity : 0 < 2 * (M : ℝ))] at htri; nlinarith [abs_nonneg c]
  have hM_le_abs := hM.trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |2 * (M : ℝ) + c| * |Real.log (Real.Gamma ((M : ℝ) + a)) - logGammaAsymp (M : ℝ) a|
      ≤ ((2 + |c|) * (M : ℝ)) * (|C| / (M : ℝ) ^ 2) :=
        mul_le_mul hlin hM_le_abs (abs_nonneg _) (by positivity)
    _ = ((2 + |c|) * |C|) / (M : ℝ) := by field_simp

private noncomputable def gammaBarnesGErr (a c : ℝ) (M : ℕ) : ℝ :=
  (2 * (M : ℝ) + c) * (Real.log (Real.Gamma ((M : ℝ) + a)) - logGammaAsymp (M : ℝ) a) -
    2 * (Real.log (Real.barnesG ((M : ℝ) + a + 1)) - logBarnesGAddOneAsymp (M : ℝ) a)

private theorem tendsto_gammaBarnesGErr (a c : ℝ) :
    Tendsto (gammaBarnesGErr a c) atTop (𝓝 0) := by
  have h1 := tendsto_linear_mul_log_Gamma_add_sub a c
  have h2 : Tendsto (fun M : ℕ ↦
      Real.log (Real.barnesG ((M : ℝ) + a + 1)) - logBarnesGAddOneAsymp (M : ℝ) a) atTop (𝓝 0) :=
    ((Real.isBigO_log_barnesG_add_one_add_sub a).trans_tendsto
      tendsto_inv_atTop_zero).comp tendsto_natCast_atTop_atTop
  have hsub := h1.sub (h2.const_mul 2); rwa [mul_zero, sub_zero] at hsub

/-! ### Main Alternating Linearly Weighted Hardy Series and `x = 1` Evaluation -/

private theorem tendsto_even_weightedHardyTerm {x : ℝ} (hx : 0 < x) :
    Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 (2 * M), weightedHardyTerm x n) atTop
      (𝓝 (Real.eulerMascheroniConstant / 4 - (x - Real.log 2 - 1) / 2 -
        2 * Real.log (Real.barnesG ((x + 1) / 2) / Real.barnesG (x / 2)) +
        Real.log (Real.Gamma (x / 2)))) := by
  set y0 : ℝ := x / 2
  set y1 : ℝ := (x + 1) / 2
  have hy0 : 0 < y0 := by positivity
  have hy1 : 0 < y1 := by positivity
  set L : ℝ := Real.eulerMascheroniConstant / 4 - (x - Real.log 2 - 1) / 2 -
    2 * Real.log (Real.barnesG y1 / Real.barnesG y0) + Real.log (Real.Gamma y0)
  have heq : (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 (2 * M), weightedHardyTerm x n) =ᶠ[atTop]
      fun M : ℕ ↦ L + (-x ^ 2 / 8 - x / 4 + 1 / 6) / (M : ℝ) +
        (((M : ℝ) + 1 / 2) * eulerMaclaurinRem (2 * M) - 1 / 4 * eulerMaclaurinRem M) +
        gammaBarnesGErr y0 1 M - gammaBarnesGErr y1 2 M := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_pos : 0 < (M : ℝ) := by positivity
    rw [sum_Icc_two_mul_weightedHardyTerm hx M]
    have hH2M : (harmonic (2 * M) : ℝ) =
        Real.log 2 + Real.log (M : ℝ) + Real.eulerMascheroniConstant +
          1 / (4 * (M : ℝ)) + eulerMaclaurinRem (2 * M) := by
      have hlog : Real.log ((2 * M : ℕ) : ℝ) = Real.log 2 + Real.log (M : ℝ) := by
        push_cast; exact Real.log_mul two_ne_zero hM_pos.ne'
      have hdiv : 1 / (2 * ((2 * M : ℕ) : ℝ)) = 1 / (4 * (M : ℝ)) := by push_cast; ring
      dsimp [eulerMaclaurinRem]; linarith
    have hHM : (harmonic M : ℝ) =
        Real.log (M : ℝ) + Real.eulerMascheroniConstant +
          1 / (2 * (M : ℝ)) + eulerMaclaurinRem M := by dsimp [eulerMaclaurinRem]; linarith
    rw [hH2M, hHM]
    dsimp [L, gammaBarnesGErr, logGammaAsymp, logBarnesGAddOneAsymp, y0, y1]
    rw [Real.log_div (Real.barnesG_pos hy1).ne' (Real.barnesG_pos hy0).ne']
    field_simp [hM_pos.ne']; ring
  refine Tendsto.congr' heq.symm ?_
  have ht_rat := tendsto_const_div_atTop_nhds_zero_nat (-x ^ 2 / 8 - x / 4 + 1 / 6)
  have ht_em2M : Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1 / 2) * eulerMaclaurinRem (2 * M))
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    have hcomb := ((tendsto_nat_mul_eulerMaclaurinRem.comp h2).const_mul (1 / 2 : ℝ)).add
      ((tendsto_eulerMaclaurinRem.comp h2).const_mul (1 / 2 : ℝ))
    rw [show (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0 = 0 by ring] at hcomb
    exact hcomb.congr fun M ↦ by dsimp; push_cast; ring
  have ht_em : Tendsto (fun M : ℕ ↦
      ((M : ℝ) + 1 / 2) * eulerMaclaurinRem (2 * M) - 1 / 4 * eulerMaclaurinRem M)
      atTop (𝓝 0) := by
    simpa using ht_em2M.sub (tendsto_eulerMaclaurinRem.const_mul (1 / 4 : ℝ))
  have htotal := (((tendsto_const_nhds (x := L).add ht_rat).add ht_em).add
    (tendsto_gammaBarnesGErr y0 1)).sub (tendsto_gammaBarnesGErr y1 2)
  rwa [show L + 0 + 0 + 0 - 0 = L by ring] at htotal

/-- Closed-form evaluation of the conditionally convergent alternating linearly weighted Hardy
series: for `x > 0`,
`\sum_{n=1}^\infty (-1)^n n (H_n - \log(n+x-1) - \gamma + \frac{x}{n} - \frac{3}{2n})` converges
to `\frac{\gamma}{4} - \frac{x - \log 2 - 1}{2} - 2\log(G((x+1)/2) / G(x/2)) + \log\Gamma(x/2)`. -/
theorem tendsto_alternating_weighted_hardy {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * (n : ℝ) *
      ((harmonic n : ℝ) - Real.log ((n : ℝ) + x - 1) -
        Real.eulerMascheroniConstant + x / (n : ℝ) - 3 / (2 * (n : ℝ))))
      atTop
      (𝓝 (Real.eulerMascheroniConstant / 4 - (x - Real.log 2 - 1) / 2 -
        2 * Real.log (Real.barnesG ((x + 1) / 2) / Real.barnesG (x / 2)) +
        Real.log (Real.Gamma (x / 2)))) :=
  tendsto_sum_Icc_of_even (tendsto_even_weightedHardyTerm hx) (tendsto_weightedHardyTerm_zero hx)

/-- Closed-form evaluation of Furdui's alternating linearly weighted harmonic series (`x = 1`):
`\sum_{n=1}^\infty (-1)^n n (H_n - \log n - \gamma - \frac{1}{2n})` converges to
`\frac{\gamma + 1}{4} + \frac{7}{12}\log 2 - 3\log A`, where `A` is the Glaisher–Kinkelin
constant. -/
theorem tendsto_alternating_weighted_hardy_one :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * (n : ℝ) *
      ((harmonic n : ℝ) - Real.log (n : ℝ) -
        Real.eulerMascheroniConstant - 1 / (2 * (n : ℝ))))
      atTop
      (𝓝 ((Real.eulerMascheroniConstant + 1) / 4 + 7 / 12 * Real.log 2 -
        3 * Real.log Real.glaisherKinkelinConstant)) := by
  have h := tendsto_alternating_weighted_hardy zero_lt_one
  have hrhs : Real.eulerMascheroniConstant / 4 - ((1 : ℝ) - Real.log 2 - 1) / 2 -
      2 * Real.log (Real.barnesG (((1 : ℝ) + 1) / 2) / Real.barnesG ((1 : ℝ) / 2)) +
      Real.log (Real.Gamma ((1 : ℝ) / 2)) =
      (Real.eulerMascheroniConstant + 1) / 4 + 7 / 12 * Real.log 2 -
        3 * Real.log Real.glaisherKinkelinConstant := by
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.barnesG_one,
      one_div (Real.barnesG (1 / 2)), Real.log_inv, Real.log_barnesG_one_half,
      Real.glaisherKinkelinLog_eq_log_glaisherKinkelinConstant, Real.Gamma_one_half_eq,
      Real.log_sqrt Real.pi_pos.le]
    ring
  rw [hrhs] at h
  exact h.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ by rw [add_sub_cancel_right]; ring

/-- Closed-form evaluation of the alternating weighted shifted-logarithm difference series: for
`x > 0`, `\sum_{n=1}^\infty (-1)^n n (\log(1 + \frac{x-1}{n}) - \frac{x-1}{n})` converges to
`\frac{2x-1}{4} + \frac{\log 2}{12} - 3\log A + 2\log(G((x+1)/2)/G(x/2)) - \log\Gamma(x/2)`. -/
theorem tendsto_alternating_weighted_log_shift_sub {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * (n : ℝ) *
      (Real.log (1 + (x - 1) / (n : ℝ)) - (x - 1) / (n : ℝ)))
      atTop
      (𝓝 ((2 * x - 1) / 4 + Real.log 2 / 12 -
        3 * Real.log Real.glaisherKinkelinConstant +
        2 * Real.log (Real.barnesG ((x + 1) / 2) / Real.barnesG (x / 2)) -
        Real.log (Real.Gamma (x / 2)))) := by
  have h := tendsto_alternating_weighted_hardy_one.sub (tendsto_alternating_weighted_hardy hx)
  have hrhs : ((Real.eulerMascheroniConstant + 1) / 4 + 7 / 12 * Real.log 2 -
        3 * Real.log Real.glaisherKinkelinConstant) -
      (Real.eulerMascheroniConstant / 4 - (x - Real.log 2 - 1) / 2 -
        2 * Real.log (Real.barnesG ((x + 1) / 2) / Real.barnesG (x / 2)) +
        Real.log (Real.Gamma (x / 2))) =
      (2 * x - 1) / 4 + Real.log 2 / 12 -
        3 * Real.log Real.glaisherKinkelinConstant +
        2 * Real.log (Real.barnesG ((x + 1) / 2) / Real.barnesG (x / 2)) -
        Real.log (Real.Gamma (x / 2)) := by ring
  rw [hrhs] at h
  refine h.congr fun N ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_pos : 0 < (n : ℝ) := by positivity
  rw [log_nat_add_sub_one hx hn1]; field_simp; ring

/-! ### Exotic Specializations at `x = 1 / 2` and `x = 2 / 3` -/

/-- Specialization of the alternating linearly weighted Hardy series at `x = 1 / 2`:
`\sum_{n=1}^\infty (-1)^n n (H_n - \log(n - 1/2) - \gamma - \frac{1}{n})` converges to
`\frac{\gamma + 1}{4} - \frac{G}{\pi} - \frac{1}{4}\log(\frac{\varpi^2}{\pi})`, where `G` is
Catalan's constant and `\varpi` is the lemniscate constant. -/
theorem tendsto_alternating_weighted_hardy_one_half :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * (n : ℝ) *
      ((harmonic n : ℝ) - Real.log ((n : ℝ) - 1 / 2) -
        Real.eulerMascheroniConstant - 1 / (n : ℝ)))
      atTop
      (𝓝 ((Real.eulerMascheroniConstant + 1) / 4 -
        DirichletBeta.catalanConstant / Real.pi -
        1 / 4 * Real.log (TauCeti.Real.lemniscateConstant ^ 2 / Real.pi))) := by
  have h := tendsto_alternating_weighted_hardy (by norm_num : (0 : ℝ) < 1 / 2)
  have hrhs : Real.eulerMascheroniConstant / 4 - ((1 / 2 : ℝ) - Real.log 2 - 1) / 2 -
      2 * Real.log (Real.barnesG (((1 / 2 : ℝ) + 1) / 2) / Real.barnesG ((1 / 2 : ℝ) / 2)) +
      Real.log (Real.Gamma ((1 / 2 : ℝ) / 2)) =
      (Real.eulerMascheroniConstant + 1) / 4 -
        DirichletBeta.catalanConstant / Real.pi -
        1 / 4 * Real.log (TauCeti.Real.lemniscateConstant ^ 2 / Real.pi) := by
    have hb34 : 0 < Real.barnesG (3 / 4) := Real.barnesG_pos (by norm_num)
    have hb14 : 0 < Real.barnesG (1 / 4) := Real.barnesG_pos (by norm_num)
    have hg14 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
    have hlem : TauCeti.Real.lemniscateConstant ^ 2 / Real.pi =
        Real.Gamma (1 / 4) ^ 4 / (8 * Real.pi ^ 2) := by
      rw [TauCeti.Real.lemniscateConstant_eq_Gamma, div_pow, mul_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      field_simp [Real.pi_ne_zero]; ring
    have hlog8pi : Real.log (8 * Real.pi ^ 2) = 3 * Real.log 2 + 2 * Real.log Real.pi := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]; norm_num
    rw [show ((1 / 2 : ℝ) + 1) / 2 = 3 / 4 by norm_num, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num,
      Real.log_div hb34.ne' hb14.ne', Real.log_barnesG_three_fourths_sub_one_fourth, hlem,
      Real.log_div (pow_pos hg14 4).ne' (by positivity), Real.log_pow, hlog8pi]
    push_cast; ring
  rw [hrhs] at h
  exact h.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ by
    rw [show (n : ℝ) + 1 / 2 - 1 = (n : ℝ) - 1 / 2 by ring]; ring

/-- Specialization of the alternating linearly weighted Hardy series at `x = 2 / 3`:
`\sum_{n=1}^\infty (-1)^n n (H_n - \log(n - 1/3) - \gamma - \frac{5}{6n})` converges to
`\frac{\gamma + 1}{4} - \frac{5\kappa}{6\pi} - \log A + \frac{19}{36}\log 2 + \frac{\log 3}{24}`
`+ \frac{1}{3}\log(\Gamma(5/6) / \Gamma(1/3))`, where `\kappa` is Gieseking's constant and `A` is
the Glaisher–Kinkelin constant. -/
theorem tendsto_alternating_weighted_hardy_two_thirds :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * (n : ℝ) *
      ((harmonic n : ℝ) - Real.log ((n : ℝ) - 1 / 3) -
        Real.eulerMascheroniConstant - 5 / (6 * (n : ℝ))))
      atTop
      (𝓝 ((Real.eulerMascheroniConstant + 1) / 4 -
        5 * Real.giesekingConstant / (6 * Real.pi) -
        Real.log Real.glaisherKinkelinConstant +
        19 / 36 * Real.log 2 + Real.log 3 / 24 +
        1 / 3 * Real.log (Real.Gamma (5 / 6) / Real.Gamma (1 / 3)))) := by
  have h := tendsto_alternating_weighted_hardy (by norm_num : (0 : ℝ) < 2 / 3)
  have hrhs : Real.eulerMascheroniConstant / 4 - ((2 / 3 : ℝ) - Real.log 2 - 1) / 2 -
      2 * Real.log (Real.barnesG (((2 / 3 : ℝ) + 1) / 2) / Real.barnesG ((2 / 3 : ℝ) / 2)) +
      Real.log (Real.Gamma ((2 / 3 : ℝ) / 2)) =
      (Real.eulerMascheroniConstant + 1) / 4 -
        5 * Real.giesekingConstant / (6 * Real.pi) -
        Real.log Real.glaisherKinkelinConstant +
        19 / 36 * Real.log 2 + Real.log 3 / 24 +
        1 / 3 * Real.log (Real.Gamma (5 / 6) / Real.Gamma (1 / 3)) := by
    have hb56 : 0 < Real.barnesG (5 / 6) := Real.barnesG_pos (by norm_num)
    have hb13 : 0 < Real.barnesG (1 / 3) := Real.barnesG_pos (by norm_num)
    have hg56 : 0 < Real.Gamma (5 / 6) := Real.Gamma_pos_of_pos (by norm_num)
    have hg13 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
    have hlog12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
      rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    have hsq3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [show ((2 / 3 : ℝ) + 1) / 2 = 5 / 6 by norm_num, show (2 / 3 : ℝ) / 2 = 1 / 3 by norm_num,
      Real.log_div hb56.ne' hb13.ne', Real.log_div hg56.ne' hg13.ne',
      Real.log_barnesG_one_third, Real.log_barnesG_five_sixths, hlog12,
      Real.polygamma_one_five_sixths, Real.polygamma_one_one_third]
    field_simp [Real.pi_ne_zero, hsq3_ne]; ring
  rw [hrhs] at h
  exact h.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ by
    rw [show (n : ℝ) + 2 / 3 - 1 = (n : ℝ) - 1 / 3 by ring]; ring

end Papers.arxiv_2304_11614
