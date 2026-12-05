module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "About
   optimization of methods for mixed derivatives of bivariate functions", arXiv:2309.09710,
   https://arxiv.org/abs/2309.09710v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_09710/README.md.
-/

public import Papers.arxiv_2309_09710.Section3CThresholds

import Mathlib.Analysis.PSeries

/-!
# Section 3 Remainder Decomposition and Double-Sum Bounds in $C(Q)$

Proves the critical and supercritical inner band bounds, the full remainder series decomposition
`norm_mixedDerivC_sub_hcTruncC_decomp`, and the outer-complement and shifted hyperbolic-cross
double-sum bounds `outer_shift_complement_sum_le` and `shift_2A_bound` for Section 3 of
Y. V. Semenova and S. G. Solodky, *About optimization of methods for mixed derivatives of
bivariate functions* (`main.tex`, `arXiv:2309.09710v1`,
lines 882–999).

## Main declarations

* `inner_rem_band_eq_le`, `inner_rem_band_gt_le`, `norm_mixedDerivC_sub_hcTruncC_decomp`,
  `outer_shift_complement_sum_le`, `shift_2A_bound`.

## Source correspondence

* `main.tex`, Section 3 (lines 882–999).

## Formalization notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_09710

lemma inner_rem_band_eq_le {r₁ r₂ : ℕ} {s μ γ : ℝ} (hs : 1 ≤ s) (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (hγ : 1 ≤ γ) (hγ_eq : γ = γC₂ r₁ r₂ s μ) :
    ∃ C > 0, ∀ (n : ℝ), 2 ≤ n → ∀ l m : ℕ,
      (l, m) ∈ Real.hyperbolicCrossShift r₁ r₂ n γ →
      ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      (∑' ij : ℕ × ℕ,
        if (ij.1 ∈ Finset.Icc (l + r₁) ⌊n / ((m + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
            (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          |fourierLegendreCoeff f ij.1 ij.2| *
            (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
        else 0) ≤
      C * mixedSmoothNorm s μ f *
        n ^ (-(μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2)) *
        (Real.log n) ^ (1 - 1 / s) := by
  set α₁ := μ - 2 * (r₁ : ℝ) + 3 / 2
  set α₂ := μ - 2 * (r₂ : ℝ) + 3 / 2
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  have hβ₁_pos : 0 < β₁ := by
    have : 1 / s ≤ 1 := div_le_one_of_le₀ hs (by linarith)
    dsimp [β₁]; linarith
  have hγ_pos : 0 < γ := by linarith
  have hβ₂_pos : 0 < β₂ := by
    have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr
    dsimp [β₁, β₂] at hβ₁_pos ⊢; linarith
  have hratio : β₂ / γ = β₁ := by
    rw [hγ_eq, γC₂_def]
    change β₂ / (β₂ / β₁) = β₁
    field_simp [hβ₁_pos.ne', hβ₂_pos.ne']
  rcases eq_or_lt_of_le hs with rfl | hs1
  · refine ⟨1, zero_lt_one, fun n hn l m _ f hf ↦ ?_⟩
    set M := ((m + r₂ : ℕ) : ℝ)
    have hn_pos : 0 < n := by linarith
    have hhold := (holder_tsum_rem (le_refl 1) hμ hr hf
      (fun ij ↦ ij.1 ∈ Finset.Icc (l + r₁) ⌊n / M ^ γ⌋₊ ∧
        (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ))).2.1 rfl
      (n ^ (-β₁)) (by positivity) fun ij hij hk1 _ ↦ ?_
    · simpa [sub_self, Real.rpow_zero] using hhold
    · have hk_pos : (0 : ℝ) < ij.1 := Nat.cast_pos.mpr hk1
      have hb1 : μ - 2 * (r₁ : ℝ) + 3 / 2 = β₁ := by dsimp [β₁]; norm_num; ring
      have hb2 : μ - 2 * (r₂ : ℝ) + 3 / 2 = β₂ := by dsimp [β₂]; norm_num; ring
      rw [hb1, hb2]
      have hβ₂_pos : 0 < β₂ := by
        have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr
        dsimp [β₂]; linarith [show (1 / (1 : ℝ)) = 1 by norm_num]
      have hj_le : (ij.2 : ℝ) ^ (-β₂) ≤ ((n / (ij.1 : ℝ)) ^ (1 / γ)) ^ (-β₂) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hij.2.le (by linarith)
      calc (ij.1 : ℝ) ^ (-β₁) * (ij.2 : ℝ) ^ (-β₂)
          ≤ (ij.1 : ℝ) ^ (-β₁) * ((n / (ij.1 : ℝ)) ^ (1 / γ)) ^ (-β₂) :=
            mul_le_mul_of_nonneg_left hj_le (by positivity)
        _ = n ^ (-(β₂ / γ)) * ((ij.1 : ℝ) ^ (-β₁) * (ij.1 : ℝ) ^ (β₂ / γ)) := by
            rw [← Real.rpow_mul (by positivity), Real.div_rpow hn_pos.le hk_pos.le,
              div_eq_mul_inv, ← Real.rpow_neg hk_pos.le]
            have he1 : 1 / γ * -β₂ = -(β₂ / γ) := by ring
            have he2 : -(-(β₂ / γ)) = β₂ / γ := neg_neg _
            rw [he1, he2]; ring
        _ = n ^ (-β₁) := by
            rw [hratio, ← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  · set q := s / (s - 1)
    have hs_pos : 0 < s := by linarith
    have hsm1 : 0 < s - 1 := by linarith
    have hq_pos : 0 < q := div_pos hs_pos hsm1
    have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr
    have hα2_q : -α₂ * q < -1 := by
      have hlt : -α₂ < -(s - 1) / s := by
        have : -(s - 1) / s = -(1 - 1 / s) := by field_simp [hs_pos.ne']
        dsimp [α₂]; linarith
      calc -α₂ * q < (-(s - 1) / s) * (s / (s - 1)) := mul_lt_mul_of_pos_right hlt hq_pos
        _ = -1 := by field_simp [hs_pos.ne', hsm1.ne']
    obtain ⟨C_j, hC_j, htj⟩ := Real.tsum_ite_lt_rpow_le_of_lt_neg_one hα2_q
    refine ⟨(3 * C_j) ^ (1 - 1 / s), by positivity, fun n hn l m hlm f hf ↦ ?_⟩
    set M := ((m + r₂ : ℕ) : ℝ)
    have hM_one : 1 ≤ M := by dsimp [M]; exact_mod_cast hr₂.trans (Nat.le_add_left r₂ m)
    have hMγ_one : 1 ≤ M ^ γ := Real.one_le_rpow hM_one hγ_pos.le
    have hn_pos : 0 < n := by linarith
    let S := Finset.Icc (l + r₁) ⌊n / M ^ γ⌋₊
    have hhold := (holder_tsum_rem hs hμ hr hf
      (fun ij ↦ ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ))).2.2 hs1
    let g : ℕ → ℕ → ℝ := fun k j ↦
      if (n / (k : ℝ)) ^ (1 / γ) < (j : ℝ) then
        (k : ℝ) ^ (-α₁ * q) * (j : ℝ) ^ (-α₂ * q)
      else 0
    have hg_sum : ∀ k ∈ S, Summable (g k) := by
      intro k _
      refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp [g]; split_ifs <;> positivity)
        (fun _ ↦ by dsimp [g]; split_ifs <;> [exact le_rfl; positivity])
        ((Real.summable_nat_rpow.mpr hα2_q).mul_left ((k : ℝ) ^ (-α₁ * q)))
    obtain ⟨hS_sum, hS_eq⟩ := tsum_ite_mem_finset_fst hg_sum
    have hsub : (∑' ij : ℕ × ℕ,
        if (ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q)
        else 0) ≤ ∑ k ∈ S, ∑' j : ℕ, g k j := by
      rw [← hS_eq]
      have hpt : ∀ ij : ℕ × ℕ,
          (if (ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
            (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q)
          else 0) ≤ if ij.1 ∈ S then g ij.1 ij.2 else 0 := by
        intro ij
        dsimp [g]
        by_cases h1 : (ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2
        · simp [h1]
        · simp only [h1, ↓reduceIte]; split_ifs <;> positivity
      have hs_lhs : Summable (fun ij : ℕ × ℕ ↦
          if (ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
            (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q)
          else 0) :=
        Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hpt hS_sum
      exact hs_lhs.tsum_le_tsum hpt hS_sum
    have hinner_k : ∀ k ∈ S, (∑' j : ℕ, g k j) ≤ C_j * n ^ (-β₁ * q) * (k : ℝ) ^ (-1 : ℝ) := by
      intro k hk
      have hk1 : 1 ≤ k := hr₁.trans ((Nat.le_add_left r₁ l).trans (Finset.mem_Icc.mp hk).1)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk_div : (k : ℝ) ≤ n / M ^ γ :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le (by positivity))
      have hM_nk : 1 ≤ (n / (k : ℝ)) ^ (1 / γ) := by
        have h1 : 1 ≤ n / (k : ℝ) :=
          (one_le_div hk_pos).mpr (by nlinarith [(le_div_iff₀ (by positivity)).mp hk_div])
        exact Real.one_le_rpow h1 (one_div_nonneg.mpr hγ_pos.le)
      have hg_fact : (∑' j : ℕ, g k j) = (k : ℝ) ^ (-α₁ * q) *
          ∑' j : ℕ, if (n / (k : ℝ)) ^ (1 / γ) < (j : ℝ) then (j : ℝ) ^ (-α₂ * q) else 0 := by
        rw [← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        dsimp [g]; split_ifs <;> ring
      rw [hg_fact]
      have hj_bd := htj ((n / (k : ℝ)) ^ (1 / γ)) hM_nk
      have hexp2 : -α₂ * q + 1 = -β₂ * q := by
        dsimp [α₂, β₂, q]; field_simp [hs_pos.ne', hsm1.ne']; ring
      have hexp_n : -(β₂ / γ) * q = -β₁ * q := by rw [hratio]
      have hexp1 : -α₁ * q + β₁ * q = -1 := by
        dsimp [α₁, β₁, q]; field_simp [hs_pos.ne', hsm1.ne']; ring
      calc (k : ℝ) ^ (-α₁ * q) *
            ∑' j : ℕ, (if (n / (k : ℝ)) ^ (1 / γ) < (j : ℝ) then (j : ℝ) ^ (-α₂ * q) else 0)
          ≤ (k : ℝ) ^ (-α₁ * q) * (C_j * ((n / (k : ℝ)) ^ (1 / γ)) ^ (-α₂ * q + 1)) :=
            mul_le_mul_of_nonneg_left hj_bd (by positivity)
        _ = C_j * n ^ (-(β₂ / γ) * q) * ((k : ℝ) ^ (-α₁ * q) * (k : ℝ) ^ ((β₂ / γ) * q)) := by
            rw [hexp2, ← Real.rpow_mul (by positivity),
              show 1 / γ * (-β₂ * q) = -(β₂ / γ) * q by ring,
              Real.div_rpow hn_pos.le hk_pos.le, div_eq_mul_inv, ← Real.rpow_neg hk_pos.le,
              show -(-(β₂ / γ) * q) = (β₂ / γ) * q by ring]
            ring
        _ = C_j * n ^ (-β₁ * q) * (k : ℝ) ^ (-1 : ℝ) := by
            rw [hratio, ← Real.rpow_add hk_pos, hexp1]
    have hS_sub : S ⊆ (Finset.Icc 1 ⌊n⌋₊).filter (fun k : ℕ ↦ (1 : ℝ) ≤ (k : ℝ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk1 : 1 ≤ k := hr₁.trans ((Nat.le_add_left r₁ l).trans hk.1)
      have hfl_n : ⌊n / M ^ γ⌋₊ ≤ ⌊n⌋₊ :=
        Nat.floor_mono (div_le_self hn_pos.le hMγ_one)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk.2.trans hfl_n⟩,
        by exact_mod_cast hk1⟩
    have hsum_k : ∑ k ∈ S, ∑' j : ℕ, g k j ≤ (3 * C_j) * n ^ (-β₁ * q) * Real.log n := by
      have hharm : ∑ k ∈ S, (k : ℝ) ^ (-1 : ℝ) ≤ 3 * Real.log n :=
        (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity).trans
          (Real.sum_rpow_neg_one_filter_le le_rfl hn)
      calc ∑ k ∈ S, ∑' j : ℕ, g k j
          ≤ ∑ k ∈ S, C_j * n ^ (-β₁ * q) * (k : ℝ) ^ (-1 : ℝ) := Finset.sum_le_sum hinner_k
        _ = C_j * n ^ (-β₁ * q) * ∑ k ∈ S, (k : ℝ) ^ (-1 : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ C_j * n ^ (-β₁ * q) * (3 * Real.log n) :=
            mul_le_mul_of_nonneg_left hharm (by positivity)
        _ = (3 * C_j) * n ^ (-β₁ * q) * Real.log n := by ring
    have hexp_pos : 0 ≤ 1 - 1 / s := by
      have : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs_pos.le
      linarith
    have hq_inv : q * (1 - 1 / s) = 1 := by
      dsimp [q]; field_simp [hs_pos.ne', hsm1.ne']
    have hlog_nn : 0 ≤ Real.log n :=
      ((Real.log_pos one_lt_two).trans_le (Real.log_le_log two_pos hn)).le
    have hpow_bd : (∑' ij : ℕ × ℕ,
          if (ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
            (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q)
          else 0) ^ (1 - 1 / s) ≤
        (3 * C_j) ^ (1 - 1 / s) * n ^ (-β₁) * (Real.log n) ^ (1 - 1 / s) := by
      calc _ ≤ ((3 * C_j) * n ^ (-β₁ * q) * Real.log n) ^ (1 - 1 / s) :=
            Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by split_ifs <;> positivity)
              (hsub.trans hsum_k) hexp_pos
        _ = (3 * C_j) ^ (1 - 1 / s) * (n ^ (-β₁ * q)) ^ (1 - 1 / s) *
              (Real.log n) ^ (1 - 1 / s) := by
            rw [Real.mul_rpow (by positivity) hlog_nn,
              Real.mul_rpow (by positivity) (by positivity)]
        _ = (3 * C_j) ^ (1 - 1 / s) * n ^ (-β₁) * (Real.log n) ^ (1 - 1 / s) := by
            rw [← Real.rpow_mul hn_pos.le, mul_assoc (-β₁), hq_inv, mul_one]
    calc _ ≤ mixedSmoothNorm s μ f * _ := hhold
      _ ≤ mixedSmoothNorm s μ f *
            ((3 * C_j) ^ (1 - 1 / s) * n ^ (-β₁) * (Real.log n) ^ (1 - 1 / s)) :=
          mul_le_mul_of_nonneg_left hpow_bd (mixedSmoothNorm_nonneg s μ f)
      _ = (3 * C_j) ^ (1 - 1 / s) * mixedSmoothNorm s μ f * n ^ (-β₁) *
            (Real.log n) ^ (1 - 1 / s) := by ring

lemma inner_rem_band_gt_le {r₁ r₂ : ℕ} {s μ γ : ℝ} (hs : 1 ≤ s) (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (hγ : 1 ≤ γ) (hγ_gt : γC₂ r₁ r₂ s μ < γ) :
    ∃ C > 0, ∀ (n : ℝ), 2 ≤ n → ∀ l m : ℕ,
      (l, m) ∈ Real.hyperbolicCrossShift r₁ r₂ n γ →
      ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      (∑' ij : ℕ × ℕ,
        if (ij.1 ∈ Finset.Icc (l + r₁) ⌊n / ((m + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
            (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          |fourierLegendreCoeff f ij.1 ij.2| *
            (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
        else 0) ≤
      C * mixedSmoothNorm s μ f *
        n ^ (-(μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) / γ) *
        ((l + r₁ : ℕ) : ℝ) ^
          ((μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) / γ - (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2)) := by
  set α₁ := μ - 2 * (r₁ : ℝ) + 3 / 2
  set α₂ := μ - 2 * (r₂ : ℝ) + 3 / 2
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  have hβ₁_pos : 0 < β₁ := by
    have : 1 / s ≤ 1 := div_le_one_of_le₀ hs (by linarith)
    dsimp [β₁]; linarith
  have hγ_pos : 0 < γ := by linarith
  have hdiff_neg : β₂ / γ - β₁ < 0 := by
    rw [γC₂_def] at hγ_gt
    have hgt : β₂ < γ * β₁ := (div_lt_iff₀ hβ₁_pos).mp hγ_gt
    have : β₂ / γ < β₁ := (div_lt_iff₀ hγ_pos).mpr (by linarith)
    linarith
  rcases eq_or_lt_of_le hs with rfl | hs1
  · refine ⟨1, zero_lt_one, fun n hn l m _ f hf ↦ ?_⟩
    set L := ((l + r₁ : ℕ) : ℝ)
    set M := ((m + r₂ : ℕ) : ℝ)
    have hL_pos : 0 < L := by dsimp [L]; exact Nat.cast_pos.mpr (by omega)
    have hn_pos : 0 < n := by linarith
    have hhold := (holder_tsum_rem (le_refl 1) hμ hr hf
      (fun ij ↦ ij.1 ∈ Finset.Icc (l + r₁) ⌊n / M ^ γ⌋₊ ∧
        (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ))).2.1 rfl
      (n ^ (-β₂ / γ) * L ^ (β₂ / γ - β₁)) (by positivity) fun ij hij hk1 _ ↦ ?_
    · linarith
    · have hk_pos : (0 : ℝ) < ij.1 := Nat.cast_pos.mpr hk1
      have hk_ge : L ≤ (ij.1 : ℝ) := by dsimp [L]; exact_mod_cast (Finset.mem_Icc.mp hij.1).1
      have hb1 : μ - 2 * (r₁ : ℝ) + 3 / 2 = β₁ := by dsimp [β₁]; norm_num; ring
      have hb2 : μ - 2 * (r₂ : ℝ) + 3 / 2 = β₂ := by dsimp [β₂]; norm_num; ring
      rw [hb1, hb2]
      have hβ₂_pos : 0 < β₂ := by
        have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr
        dsimp [β₂]; linarith [show (1 / (1 : ℝ)) = 1 by norm_num]
      have hj_le : (ij.2 : ℝ) ^ (-β₂) ≤ ((n / (ij.1 : ℝ)) ^ (1 / γ)) ^ (-β₂) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hij.2.le (by linarith)
      calc (ij.1 : ℝ) ^ (-β₁) * (ij.2 : ℝ) ^ (-β₂)
          ≤ (ij.1 : ℝ) ^ (-β₁) * ((n / (ij.1 : ℝ)) ^ (1 / γ)) ^ (-β₂) :=
            mul_le_mul_of_nonneg_left hj_le (by positivity)
        _ = n ^ (-β₂ / γ) * ((ij.1 : ℝ) ^ (-β₁) * (ij.1 : ℝ) ^ (β₂ / γ)) := by
            rw [← Real.rpow_mul (by positivity), Real.div_rpow hn_pos.le hk_pos.le,
              div_eq_mul_inv, ← Real.rpow_neg hk_pos.le]
            have he1 : 1 / γ * -β₂ = -β₂ / γ := by ring
            have he2 : -(-β₂ / γ) = β₂ / γ := by ring
            rw [he1, he2]; ring
        _ = n ^ (-β₂ / γ) * (ij.1 : ℝ) ^ (β₂ / γ - β₁) := by
            rw [← Real.rpow_add hk_pos, show -β₁ + β₂ / γ = β₂ / γ - β₁ by ring]
        _ ≤ n ^ (-β₂ / γ) * L ^ (β₂ / γ - β₁) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hL_pos hk_ge hdiff_neg.le)
              (by positivity)
  · set q := s / (s - 1)
    have hs_pos : 0 < s := by linarith
    have hsm1 : 0 < s - 1 := by linarith
    have hq_pos : 0 < q := div_pos hs_pos hsm1
    have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr
    have hα2_q : -α₂ * q < -1 := by
      have hlt : -α₂ < -(s - 1) / s := by
        have : -(s - 1) / s = -(1 - 1 / s) := by field_simp [hs_pos.ne']
        dsimp [α₂]; linarith
      calc -α₂ * q < (-(s - 1) / s) * (s / (s - 1)) := mul_lt_mul_of_pos_right hlt hq_pos
        _ = -1 := by field_simp [hs_pos.ne', hsm1.ne']
    have hκ : (β₂ / γ - β₁) * q - 1 < -1 := by nlinarith [mul_neg_of_neg_of_pos hdiff_neg hq_pos]
    obtain ⟨C_j, hC_j, htj⟩ := Real.tsum_ite_lt_rpow_le_of_lt_neg_one hα2_q
    obtain ⟨C_k, hC_k, htk⟩ := Real.sum_rpow_filter_le_of_lt_neg_one hκ
    refine ⟨(C_j * C_k) ^ (1 - 1 / s), by positivity, fun n hn l m _ f hf ↦ ?_⟩
    set L := ((l + r₁ : ℕ) : ℝ)
    set M := ((m + r₂ : ℕ) : ℝ)
    have hL_one : 1 ≤ L := by dsimp [L]; exact_mod_cast hr₁.trans (Nat.le_add_left r₁ l)
    have hL_pos : 0 < L := by linarith
    have hn_pos : 0 < n := by linarith
    let S := Finset.Icc (l + r₁) ⌊n / M ^ γ⌋₊
    have hhold := (holder_tsum_rem hs hμ hr hf
      (fun ij ↦ ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ))).2.2 hs1
    let g : ℕ → ℕ → ℝ := fun k j ↦
      if (n / (k : ℝ)) ^ (1 / γ) < (j : ℝ) then
        (k : ℝ) ^ (-α₁ * q) * (j : ℝ) ^ (-α₂ * q)
      else 0
    have hg_sum : ∀ k ∈ S, Summable (g k) := by
      intro k _
      refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp [g]; split_ifs <;> positivity)
        (fun _ ↦ by dsimp [g]; split_ifs <;> [exact le_rfl; positivity])
        ((Real.summable_nat_rpow.mpr hα2_q).mul_left ((k : ℝ) ^ (-α₁ * q)))
    obtain ⟨hS_sum, hS_eq⟩ := tsum_ite_mem_finset_fst hg_sum
    have hsub : (∑' ij : ℕ × ℕ,
        if (ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q)
        else 0) ≤ ∑ k ∈ S, ∑' j : ℕ, g k j := by
      rw [← hS_eq]
      have hpt : ∀ ij : ℕ × ℕ,
          (if (ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
            (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q)
          else 0) ≤ if ij.1 ∈ S then g ij.1 ij.2 else 0 := by
        intro ij
        dsimp [g]
        by_cases h1 : (ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2
        · simp [h1]
        · simp only [h1, ↓reduceIte]; split_ifs <;> positivity
      have hs_lhs : Summable (fun ij : ℕ × ℕ ↦
          if (ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
            (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q)
          else 0) :=
        Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hpt hS_sum
      exact hs_lhs.tsum_le_tsum hpt hS_sum
    have hinner_k : ∀ k ∈ S, (∑' j : ℕ, g k j) ≤
        C_j * n ^ (-β₂ * q / γ) * (k : ℝ) ^ ((β₂ / γ - β₁) * q - 1) := by
      intro k hk
      have hk1 : 1 ≤ k := hr₁.trans ((Nat.le_add_left r₁ l).trans (Finset.mem_Icc.mp hk).1)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk_div : (k : ℝ) ≤ n / M ^ γ :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le (by positivity))
      have hM_nk : 1 ≤ (n / (k : ℝ)) ^ (1 / γ) := by
        have hM1 : (1 : ℝ) ≤ M ^ γ :=
          Real.one_le_rpow (by dsimp [M]; exact_mod_cast hr₂.trans (Nat.le_add_left r₂ m))
            hγ_pos.le
        have h1 : 1 ≤ n / (k : ℝ) :=
          (one_le_div hk_pos).mpr (by nlinarith [(le_div_iff₀ (by positivity)).mp hk_div])
        exact Real.one_le_rpow h1 (one_div_nonneg.mpr hγ_pos.le)
      have hg_fact : (∑' j : ℕ, g k j) = (k : ℝ) ^ (-α₁ * q) *
          ∑' j : ℕ, if (n / (k : ℝ)) ^ (1 / γ) < (j : ℝ) then (j : ℝ) ^ (-α₂ * q) else 0 := by
        rw [← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        dsimp [g]; split_ifs <;> ring
      rw [hg_fact]
      have hj_bd := htj ((n / (k : ℝ)) ^ (1 / γ)) hM_nk
      have hexp2 : -α₂ * q + 1 = -β₂ * q := by
        dsimp [α₂, β₂, q]; field_simp [hs_pos.ne', hsm1.ne']; ring
      have hexp1 : -α₁ * q + β₂ * q / γ = (β₂ / γ - β₁) * q - 1 := by
        dsimp [α₁, β₁, q]; field_simp [hs_pos.ne', hsm1.ne', hγ_pos.ne']; ring
      calc (k : ℝ) ^ (-α₁ * q) *
            ∑' j : ℕ, (if (n / (k : ℝ)) ^ (1 / γ) < (j : ℝ) then (j : ℝ) ^ (-α₂ * q) else 0)
          ≤ (k : ℝ) ^ (-α₁ * q) * (C_j * ((n / (k : ℝ)) ^ (1 / γ)) ^ (-α₂ * q + 1)) :=
            mul_le_mul_of_nonneg_left hj_bd (by positivity)
        _ = C_j * n ^ (-β₂ * q / γ) * ((k : ℝ) ^ (-α₁ * q) * (k : ℝ) ^ (β₂ * q / γ)) := by
            rw [hexp2, ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
              Real.div_rpow hn_pos.le hk_pos.le, div_eq_mul_inv, ← Real.rpow_neg hk_pos.le,
              show -(-β₂ * q / γ) = β₂ * q / γ by ring]
            ring
        _ = C_j * n ^ (-β₂ * q / γ) * (k : ℝ) ^ ((β₂ / γ - β₁) * q - 1) := by
            rw [← Real.rpow_add hk_pos, hexp1]
    have hS_sub : S ⊆ (Finset.Icc 1 ⌊n / M ^ γ⌋₊).filter (fun k : ℕ ↦ L ≤ (k : ℝ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hr₁.trans ((Nat.le_add_left r₁ l).trans hk.1), hk.2⟩,
          by dsimp [L]; exact_mod_cast hk.1⟩
    have hsum_k : ∑ k ∈ S, ∑' j : ℕ, g k j ≤
        (C_j * C_k) * n ^ (-β₂ * q / γ) * L ^ ((β₂ / γ - β₁) * q) := by
      have hk_bd : ∑ k ∈ S, (k : ℝ) ^ ((β₂ / γ - β₁) * q - 1) ≤
          C_k * L ^ ((β₂ / γ - β₁) * q) := by
        have h1 := htk L (n / M ^ γ) hL_one
        rw [sub_add_cancel] at h1
        exact (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity).trans h1
      calc ∑ k ∈ S, ∑' j : ℕ, g k j
          ≤ ∑ k ∈ S, C_j * n ^ (-β₂ * q / γ) * (k : ℝ) ^ ((β₂ / γ - β₁) * q - 1) :=
            Finset.sum_le_sum hinner_k
        _ = C_j * n ^ (-β₂ * q / γ) * ∑ k ∈ S, (k : ℝ) ^ ((β₂ / γ - β₁) * q - 1) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C_j * n ^ (-β₂ * q / γ) * (C_k * L ^ ((β₂ / γ - β₁) * q)) :=
            mul_le_mul_of_nonneg_left hk_bd (by positivity)
        _ = (C_j * C_k) * n ^ (-β₂ * q / γ) * L ^ ((β₂ / γ - β₁) * q) := by ring
    have hexp_pos : 0 ≤ 1 - 1 / s := by
      have : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs_pos.le
      linarith
    have hq_inv : q * (1 - 1 / s) = 1 := by
      dsimp [q]; field_simp [hs_pos.ne', hsm1.ne']
    have hpow_bd : (∑' ij : ℕ × ℕ,
          if (ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
            (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q)
          else 0) ^ (1 - 1 / s) ≤
        (C_j * C_k) ^ (1 - 1 / s) * n ^ (-β₂ / γ) * L ^ (β₂ / γ - β₁) := by
      calc _ ≤ ((C_j * C_k) * n ^ (-β₂ * q / γ) * L ^ ((β₂ / γ - β₁) * q)) ^ (1 - 1 / s) :=
            Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by split_ifs <;> positivity)
              (hsub.trans hsum_k) hexp_pos
        _ = (C_j * C_k) ^ (1 - 1 / s) * (n ^ (-β₂ * q / γ)) ^ (1 - 1 / s) *
              (L ^ ((β₂ / γ - β₁) * q)) ^ (1 - 1 / s) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
        _ = (C_j * C_k) ^ (1 - 1 / s) * n ^ (-β₂ / γ) * L ^ (β₂ / γ - β₁) := by
            rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hL_pos.le,
              show -β₂ * q / γ * (1 - 1 / s) = (-β₂ / γ) * (q * (1 - 1 / s)) by ring,
              mul_assoc (β₂ / γ - β₁), hq_inv, mul_one, mul_one]
    calc _ ≤ mixedSmoothNorm s μ f * _ := hhold
      _ ≤ mixedSmoothNorm s μ f * ((C_j * C_k) ^ (1 - 1 / s) * n ^ (-β₂ / γ) * L ^ (β₂ / γ - β₁)) :=
          mul_le_mul_of_nonneg_left hpow_bd (mixedSmoothNorm_nonneg s μ f)
      _ = (C_j * C_k) ^ (1 - 1 / s) * mixedSmoothNorm s μ f *
            n ^ (-β₂ / γ) * L ^ (β₂ / γ - β₁) := by
          ring

lemma norm_mixedDerivC_sub_hcTruncC_decomp {r₁ r₂ : ℕ} {s μ γ n : ℝ}
    (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁)
    (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) (hγ : 1 ≤ γ) {f : L2Square}
    (hf : MemMixedSmoothSpace s μ f) :
    ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
      (2 : ℝ) ^ (r₁ + r₂ + 1) *
        ((∑' lm : ℕ × ℕ,
          if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
            ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
              ∑' ij : ℕ × ℕ,
                if (((lm.1 + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧
                    ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
                  |fourierLegendreCoeff f ij.1 ij.2| *
                    (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
                else 0
          else 0) +
        ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
          ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
            ((∑' ij : ℕ × ℕ,
              if (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ + 0 ≤ (ij.1 : ℝ) ∧
                  ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
                |fourierLegendreCoeff f ij.1 ij.2| *
                  (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
              else 0) +
            (∑' ij : ℕ × ℕ,
              if (ij.1 ∈ Finset.Icc (lm.1 + r₁) ⌊n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
                  (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
                |fourierLegendreCoeff f ij.1 ij.2| *
                  (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
              else 0))) := by
  classical
  have hr₁ : 1 ≤ r₁ := hr₂.trans hr
  have hγ_pos : 0 < γ := by linarith
  let Ω := Real.hyperbolicCross r₁ r₂ n γ
  let S := Real.hyperbolicCrossShift r₁ r₂ n γ
  let w : ℕ × ℕ → ℝ := fun ij ↦
    |fourierLegendreCoeff f ij.1 ij.2| *
      (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
  have hw_all : Summable (fun ij : ℕ × ℕ ↦ if 1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0) := by
    simpa using (holder_tsum_rem hs hμ hr hf (fun _ ↦ True)).1
  have hstep1 := norm_mixedDerivC_sub_truncOpC_le hs hr₂ hr hμ Ω hf
  rw [← hcTruncC_def] at hstep1
  have hterm_lm : ∀ lm : ℕ × ℕ,
      Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
        |∑' ij : ℕ × ℕ,
          if ij ∉ Ω then
            fourierLegendreCoeff f ij.1 ij.2 *
              fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2
          else 0| ≤
      (2 : ℝ) ^ (r₁ + r₂ + 1) *
        ((if lm ∉ S then
          ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
            ∑' ij : ℕ × ℕ,
              if (((lm.1 + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧
                  ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0
        else 0) +
        (if lm ∈ S then
          ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
            ((∑' ij : ℕ × ℕ,
              if (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ + 0 ≤ (ij.1 : ℝ) ∧
                  ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0) +
            (∑' ij : ℕ × ℕ,
              if (ij.1 ∈ Finset.Icc (lm.1 + r₁) ⌊n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
                  (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij
              else 0))
        else 0)) := by
    rintro ⟨l, m⟩
    have hsqrt_pos : 0 < Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) := by
      positivity
    have hpt : ∀ ij : ℕ × ℕ,
        Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
          |if ij ∉ Ω then
            fourierLegendreCoeff f ij.1 ij.2 *
              fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) l m
          else 0| ≤
        (2 : ℝ) ^ (r₁ + r₂ + 1) * ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (if ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2 then w ij else 0) := by
      rintro ⟨k, j⟩
      by_cases hmem : (k, j) ∉ Ω
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, abs_mul]
        have hcoeff_nn : 0 ≤ fourierLegendreCoeff (basisDerivL2 r₁ r₂ k j) l m := by
          rw [fourierLegendreCoeff_basisDerivL2 hr₁ hr₂ k j l m]
          exact mul_nonneg (mul_nonneg (by positivity)
            (Polynomial.legendreDerivCoeff_nonneg r₁ k l))
            (Polynomial.legendreDerivCoeff_nonneg r₂ j m)
        rw [abs_of_nonneg hcoeff_nn]
        have hbd := sqrt_mul_basisDerivL2_coeff_le hr₁ hr₂ k j l m
        calc Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
              (|fourierLegendreCoeff f k j| * fourierLegendreCoeff (basisDerivL2 r₁ r₂ k j) l m)
            = |fourierLegendreCoeff f k j| *
                (Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
                  fourierLegendreCoeff (basisDerivL2 r₁ r₂ k j) l m) := by ring
          _ ≤ |fourierLegendreCoeff f k j| *
                (if l + r₁ ≤ k ∧ m + r₂ ≤ j then
                  (2 : ℝ) ^ (r₁ + r₂ + 1) * ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
                    (k : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (j : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
                else 0) := mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
          _ = (2 : ℝ) ^ (r₁ + r₂ + 1) * ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
                (if (k, j) ∉ Ω ∧ l + r₁ ≤ k ∧ m + r₂ ≤ j then w (k, j) else 0) := by
              by_cases h1 : l + r₁ ≤ k ∧ m + r₂ ≤ j
              · simp [h1, hmem, w]; ring
              · simp [h1]
      · simp [hmem]
    have hw_sub : Summable (fun ij : ℕ × ℕ ↦
        if ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2 then w ij else 0) :=
      Summable.of_nonneg_of_le (fun _ ↦ by dsimp [w]; split_ifs <;> positivity)
        (fun ij ↦ by
          dsimp [w]
          by_cases h1 : ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2
          · have hk1 : 1 ≤ ij.1 := hr₁.trans ((Nat.le_add_left r₁ l).trans h1.2.1)
            have hj1 : 1 ≤ ij.2 := hr₂.trans ((Nat.le_add_left r₂ m).trans h1.2.2)
            simp [h1, hk1, hj1]
          · simp only [h1, ↓reduceIte]; split_ifs <;> positivity) hw_all
    have hcol : Summable (fun ij : ℕ × ℕ ↦
        if ij ∉ Ω then
          fourierLegendreCoeff f ij.1 ij.2 *
            fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) l m
        else 0) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ij ↦ ?_)
        (hw_sub.mul_left
          ((Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2))⁻¹ *
            ((2 : ℝ) ^ (r₁ + r₂ + 1) * ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2)))))
      rw [Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_left (hpt ij) (inv_nonneg.mpr hsqrt_pos.le)
      rwa [inv_mul_cancel_left₀ hsqrt_pos.ne', ← mul_assoc] at this
    have habs_le :
        Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
          |∑' ij : ℕ × ℕ,
            if ij ∉ Ω then
              fourierLegendreCoeff f ij.1 ij.2 *
                fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) l m
            else 0| ≤
        (2 : ℝ) ^ (r₁ + r₂ + 1) * ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          ∑' ij : ℕ × ℕ, if ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2 then w ij else 0 := by
      have h1 : |∑' ij : ℕ × ℕ,
            if ij ∉ Ω then
              fourierLegendreCoeff f ij.1 ij.2 *
                fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) l m
            else 0| ≤
          ∑' ij : ℕ × ℕ, |if ij ∉ Ω then
            fourierLegendreCoeff f ij.1 ij.2 *
              fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) l m else 0| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hcol.norm
      calc _ ≤ Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) * ∑' ij, _ :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ∑' ij, Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) * _ :=
            tsum_mul_left.symm
        _ ≤ ∑' ij, (2 : ℝ) ^ (r₁ + r₂ + 1) * ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
              (if ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2 then w ij else 0) :=
            (hcol.abs.mul_left _).tsum_le_tsum hpt (hw_sub.mul_left _)
        _ = _ := tsum_mul_left
    refine habs_le.trans ?_
    by_cases hS : (l, m) ∈ S
    · simp only [hS, not_true_eq_false, ite_false, ite_true, zero_add]
      let fA : ℕ × ℕ → ℝ := fun ij ↦
        if (n / ((m + r₂ : ℕ) : ℝ) ^ γ + 0 ≤ (ij.1 : ℝ) ∧
            ((m + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0
      let fB : ℕ × ℕ → ℝ := fun ij ↦
        if (ij.1 ∈ Finset.Icc (l + r₁) ⌊n / ((m + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
            (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0
      have hfA : Summable fA := (holder_tsum_rem hs hμ hr hf _).1
      have hfB : Summable fB := (holder_tsum_rem hs hμ hr hf _).1
      rw [← hfA.tsum_add hfB]
      have hsum_le : (∑' ij : ℕ × ℕ, if ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2 then w ij else 0) ≤
          ∑' ij : ℕ × ℕ, (fA ij + fB ij) := by
        refine hw_sub.tsum_le_tsum (fun ij ↦ ?_) (hfA.add hfB)
        dsimp only [fA, fB]
        have hw_nn : 0 ≤ w ij := by dsimp [w]; positivity
        by_cases hij : ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h]
          rcases hij with ⟨hnotΩ, hk_ge, hj_ge⟩
          have hk1 : 1 ≤ ij.1 := hr₁.trans ((Nat.le_add_left r₁ l).trans hk_ge)
          have hj1 : 1 ≤ ij.2 := hr₂.trans ((Nat.le_add_left r₂ m).trans hj_ge)
          have hnot_prod : n < (ij.1 : ℝ) * (ij.2 : ℝ) ^ γ := by
            by_contra hle
            push Not at hle
            exact hnotΩ ((Real.mem_hyperbolicCross_iff hr₁ hr₂ hγ).mpr
              ⟨(Nat.le_add_left r₁ l).trans hk_ge, (Nat.le_add_left r₂ m).trans hj_ge, hle⟩)
          by_cases hk_cut : n / ((m + r₂ : ℕ) : ℝ) ^ γ ≤ (ij.1 : ℝ)
          · have hA_true : (n / ((m + r₂ : ℕ) : ℝ) ^ γ + 0 ≤ (ij.1 : ℝ) ∧
                ((m + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 :=
              ⟨⟨by linarith, by exact_mod_cast hj_ge⟩, hk1, hj1⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hA_true h]
            have hB_nn : 0 ≤ (if (ij.1 ∈ Finset.Icc (l + r₁) ⌊n / ((m + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
                (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0) :=
              by split_ifs <;> [exact hw_nn; exact le_rfl]
            linarith
          · push Not at hk_cut
            have hn_nn : 0 ≤ n := by
              have hLM := (Real.mem_hyperbolicCrossShift_iff hr₁ hr₂ hγ).mp hS
              exact le_trans (by positivity) hLM
            have hk_icc : ij.1 ∈ Finset.Icc (l + r₁) ⌊n / ((m + r₂ : ℕ) : ℝ) ^ γ⌋₊ :=
              Finset.mem_Icc.mpr ⟨hk_ge, Nat.le_floor hk_cut.le⟩
            have hk_pos : (0 : ℝ) < ij.1 := Nat.cast_pos.mpr hk1
            have hj_gt : (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ) := by
              have hdiv : n / (ij.1 : ℝ) < (ij.2 : ℝ) ^ γ := (div_lt_iff₀' hk_pos).mpr hnot_prod
              have hpow :=
                Real.rpow_lt_rpow (div_nonneg hn_nn hk_pos.le) hdiv (one_div_pos.mpr hγ_pos)
              rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hγ_pos.ne',
                Real.rpow_one] at hpow
            have hB_true : (ij.1 ∈ Finset.Icc (l + r₁) ⌊n / ((m + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
                (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 :=
              ⟨⟨hk_icc, hj_gt⟩, hk1, hj1⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hB_true h]
            have hA_nn : 0 ≤ (if (n / ((m + r₂ : ℕ) : ℝ) ^ γ + 0 ≤ (ij.1 : ℝ) ∧
                ((m + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0) :=
              by split_ifs <;> [exact hw_nn; exact le_rfl]
            linarith
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
          exact add_nonneg (by split_ifs <;> [exact hw_nn; exact le_rfl])
            (by split_ifs <;> [exact hw_nn; exact le_rfl])
      calc (2 : ℝ) ^ (r₁ + r₂ + 1) * ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            (∑' ij : ℕ × ℕ, if ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2 then w ij else 0)
          = (2 : ℝ) ^ (r₁ + r₂ + 1) * (((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
              ∑' ij : ℕ × ℕ, if ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2 then w ij else 0) := by
            ring
        _ ≤ (2 : ℝ) ^ (r₁ + r₂ + 1) * (((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
              ∑' ij : ℕ × ℕ, (fA ij + fB ij)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity))
              (by positivity)
    · simp only [hS, not_false_eq_true, ite_true, ite_false, add_zero]
      have hfOut : Summable (fun ij : ℕ × ℕ ↦
          if (((l + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧ ((m + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧
              1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0) :=
        (holder_tsum_rem hs hμ hr hf _).1
      have hsum_le : (∑' ij : ℕ × ℕ, if ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2 then w ij else 0) ≤
          ∑' ij : ℕ × ℕ,
            if (((l + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧ ((m + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧
                1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0 := by
        refine hw_sub.tsum_le_tsum (fun ij ↦ ?_) hfOut
        have hw_nn : 0 ≤ w ij := by dsimp [w]; positivity
        by_cases hij : ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2
        · have htrue : (((l + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧ ((m + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧
              1 ≤ ij.1 ∧ 1 ≤ ij.2 :=
            ⟨⟨by exact_mod_cast hij.2.1, by exact_mod_cast hij.2.2⟩,
              hr₁.trans ((Nat.le_add_left r₁ l).trans hij.2.1),
              hr₂.trans ((Nat.le_add_left r₂ m).trans hij.2.2)⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, ite_eq_left_iff.mpr fun h ↦ absurd htrue h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
          split_ifs <;> [exact hw_nn; exact le_rfl]
      calc (2 : ℝ) ^ (r₁ + r₂ + 1) * ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            (∑' ij : ℕ × ℕ, if ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2 then w ij else 0)
          = (2 : ℝ) ^ (r₁ + r₂ + 1) * (((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
              ∑' ij : ℕ × ℕ, if ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2 then w ij else 0) := by
            ring
        _ ≤ (2 : ℝ) ^ (r₁ + r₂ + 1) * (((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
              ∑' ij : ℕ × ℕ,
                if (((l + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧ ((m + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧
                    1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity))
              (by positivity)
  obtain ⟨C_out, hC_out, hbd_out⟩ := inner_rem_tail_le hs hr₂ hr hμ
  have hout_maj : Summable (fun lm : ℕ × ℕ ↦
      if lm ∉ S then
        ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
          ∑' ij : ℕ × ℕ,
            if (((lm.1 + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧
                ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0
      else 0) := by
    set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
    set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
    have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr
    have hβ₁ : 1 - β₁ < -1 := by
      have : 1 / s ≤ 1 := div_le_one_of_le₀ hs (by linarith)
      dsimp [β₁]; linarith
    have hβ₂ : 1 - β₂ < -1 := by dsimp [β₁, β₂] at hβ₁ ⊢; linarith
    have hs1_l := Real.summable_nat_add_rpow_of_lt_neg_one hβ₁ r₁ hr₁
    have hs2_m := Real.summable_nat_add_rpow_of_lt_neg_one hβ₂ r₂ hr₂
    have hmaj := (hs1_l.mul_of_nonneg hs2_m (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)).mul_left (C_out * mixedSmoothNorm s μ f)
    have htsum_nn : ∀ lm : ℕ × ℕ,
        0 ≤ ∑' ij : ℕ × ℕ,
          if (((lm.1 + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧ ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧
              1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0 :=
      fun _ ↦ tsum_nonneg fun _ ↦ by dsimp [w]; split_ifs <;> positivity
    refine Summable.of_nonneg_of_le
      (fun lm ↦ by
        by_cases hlm : lm ∉ S
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlm h]
          exact mul_nonneg (by positivity) (htsum_nn lm)
        · simp [hlm])
      (fun lm ↦ ?_) hmaj
    by_cases hlm : lm ∉ S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlm h]
      have hL1 : 1 ≤ ((lm.1 + r₁ : ℕ) : ℝ) :=
        by exact_mod_cast hr₁.trans (Nat.le_add_left r₁ lm.1)
      have hM1 : 1 ≤ ((lm.2 + r₂ : ℕ) : ℝ) :=
        by exact_mod_cast hr₂.trans (Nat.le_add_left r₂ lm.2)
      have h1 := hbd_out _ _ hL1 hM1 f hf
      have hl_le : ((lm.1 : ℝ) + 1 / 2) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (-β₁) ≤
          ((lm.1 + r₁ : ℕ) : ℝ) ^ (1 - β₁) := by
        have hpos : (0 : ℝ) < ((lm.1 + r₁ : ℕ) : ℝ) := by linarith
        have hle : (lm.1 : ℝ) + 1 / 2 ≤ ((lm.1 + r₁ : ℕ) : ℝ) := by
          push_cast; linarith [show (1 : ℝ) ≤ r₁ by exact_mod_cast hr₁]
        calc ((lm.1 : ℝ) + 1 / 2) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (-β₁)
            ≤ ((lm.1 + r₁ : ℕ) : ℝ) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (-β₁) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
          _ = ((lm.1 + r₁ : ℕ) : ℝ) ^ (1 - β₁) := by
              conv_lhs => lhs; rw [← Real.rpow_one (((lm.1 + r₁ : ℕ) : ℝ))]
              rw [← Real.rpow_add hpos, ← sub_eq_add_neg]
      have hm_le : ((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-β₂) ≤
          ((lm.2 + r₂ : ℕ) : ℝ) ^ (1 - β₂) := by
        have hpos : (0 : ℝ) < ((lm.2 + r₂ : ℕ) : ℝ) := by linarith
        have hle : (lm.2 : ℝ) + 1 / 2 ≤ ((lm.2 + r₂ : ℕ) : ℝ) := by
          push_cast; linarith [show (1 : ℝ) ≤ r₂ by exact_mod_cast hr₂]
        calc ((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-β₂)
            ≤ ((lm.2 + r₂ : ℕ) : ℝ) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-β₂) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
          _ = ((lm.2 + r₂ : ℕ) : ℝ) ^ (1 - β₂) := by
              conv_lhs => lhs; rw [← Real.rpow_one (((lm.2 + r₂ : ℕ) : ℝ))]
              rw [← Real.rpow_add hpos, ← sub_eq_add_neg]
      calc ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) * _
          ≤ ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
              (C_out * mixedSmoothNorm s μ f *
                ((lm.1 + r₁ : ℕ) : ℝ) ^ (-β₁) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-β₂)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C_out * mixedSmoothNorm s μ f *
              ((((lm.1 : ℝ) + 1 / 2) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (-β₁)) *
                (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-β₂))) := by ring
        _ ≤ C_out * mixedSmoothNorm s μ f *
              (((lm.1 + r₁ : ℕ) : ℝ) ^ (1 - β₁) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (1 - β₂)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hl_le hm_le (by positivity) (by positivity))
              (mul_nonneg hC_out.le (mixedSmoothNorm_nonneg s μ f))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlm]
      exact mul_nonneg (mul_nonneg hC_out.le (mixedSmoothNorm_nonneg s μ f)) (by positivity)
  have hin_maj : Summable (fun lm : ℕ × ℕ ↦
      if lm ∈ S then
        ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
          ((∑' ij : ℕ × ℕ,
            if (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ + 0 ≤ (ij.1 : ℝ) ∧
                ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0) +
          (∑' ij : ℕ × ℕ,
            if (ij.1 ∈ Finset.Icc (lm.1 + r₁) ⌊n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
                (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0))
      else 0) :=
    summable_of_ne_finset_zero (s := S) fun lm hlm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hlm
  refine hstep1.trans ?_
  have hsum_step : ∑' lm : ℕ × ℕ,
      (Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
        |∑' ij : ℕ × ℕ,
          if ij ∉ Ω then
            fourierLegendreCoeff f ij.1 ij.2 *
              fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2
          else 0|) ≤
      (2 : ℝ) ^ (r₁ + r₂ + 1) *
        ((∑' lm : ℕ × ℕ,
          if lm ∉ S then
            ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
              ∑' ij : ℕ × ℕ,
                if (((lm.1 + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧
                    ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0
          else 0) +
        (∑' lm : ℕ × ℕ,
          if lm ∈ S then
            ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
              ((∑' ij : ℕ × ℕ,
                if (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ + 0 ≤ (ij.1 : ℝ) ∧
                    ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0) +
              (∑' ij : ℕ × ℕ,
                if (ij.1 ∈ Finset.Icc (lm.1 + r₁) ⌊n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
                    (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij
                else 0))
          else 0)) := by
    refine ((summable_c_truncation_series hs hr₂ hr hμ Ω hf).tsum_le_tsum hterm_lm
      ((hout_maj.add hin_maj).mul_left _)).trans_eq ?_
    rw [tsum_mul_left, hout_maj.tsum_add hin_maj]
  refine hsum_step.trans_eq ?_
  congr 2
  rw [tsum_eq_sum (s := S) fun lm hlm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hlm]
  exact Finset.sum_congr rfl fun lm hlm ↦ ite_eq_left_iff.mpr fun h ↦ absurd hlm h

lemma outer_shift_complement_sum_le {r₁ r₂ : ℕ} {γ β₁ β₂ : ℝ} (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (hγ : 1 ≤ γ) (hβ₁ : 2 < β₁) (hβ₂ : 2 < β₂) :
    ((1 - β₁ + (β₂ - 2) / γ > -1) →
      ∃ C > 0, ∀ n : ℝ, 2 ≤ n →
        (∑' lm : ℕ × ℕ,
          if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
            ((lm.1 : ℝ) + 1 / 2) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (-β₁) *
              (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-β₂))
          else 0) ≤ C * n ^ (2 - β₁)) ∧
    ((1 - β₁ + (β₂ - 2) / γ = -1) →
      ∃ C > 0, ∀ n : ℝ, 2 ≤ n →
        (∑' lm : ℕ × ℕ,
          if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
            ((lm.1 : ℝ) + 1 / 2) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (-β₁) *
              (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-β₂))
          else 0) ≤ C * n ^ (2 - β₁) * Real.log n) := by
  have hα1 : 1 - β₁ < -1 := by linarith
  have hα2 : 1 - β₂ < -1 := by linarith
  obtain ⟨C_tail, hC_tail, htail_l⟩ := Real.tsum_add_half_ite_lt_le_of_lt_neg_one hα1 r₁ hr₁
  have hs_m_full : Summable (fun m : ℕ ↦ ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-β₂)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      (Real.summable_nat_add_rpow_of_lt_neg_one hα2 r₂ hr₂)
    have hpos : (0 : ℝ) < ((m + r₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + r₂)
    have hle : (m : ℝ) + 1 / 2 ≤ ((m + r₂ : ℕ) : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ r₂ by exact_mod_cast hr₂]
    calc ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-β₂)
        ≤ ((m + r₂ : ℕ) : ℝ) * ((m + r₂ : ℕ) : ℝ) ^ (-β₂) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ((m + r₂ : ℕ) : ℝ) ^ (1 - β₂) := by
          conv_lhs => lhs; rw [← Real.rpow_one (((m + r₂ : ℕ) : ℝ))]
          rw [← Real.rpow_add hpos, ← sub_eq_add_neg]
  have hC_m_pos : 0 < ∑' m : ℕ, ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-β₂) := by
    have h0 : 0 < (((0 : ℕ) : ℝ) + 1 / 2) * (((0 + r₂ : ℕ) : ℝ)) ^ (-β₂) := by
      have : (0 : ℝ) < ((0 + r₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 0 + r₂)
      positivity
    exact h0.trans_le (hs_m_full.le_tsum 0 fun _ _ ↦ by positivity)
  have hsplit_n : ∀ n : ℝ, 2 ≤ n →
      (∑' lm : ℕ × ℕ,
        if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
          ((lm.1 : ℝ) + 1 / 2) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (-β₁) *
            (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-β₂))
        else 0) ≤
      (∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l : ℝ) + 1 / 2) * ((l + r₁ : ℕ) : ℝ) ^ (-β₁) *
        (∑' m : ℕ, if n < ((l + r₁ : ℕ) : ℝ) * ((m + r₂ : ℕ) : ℝ) ^ γ
          then ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-β₂) else 0)) +
      (C_tail * ∑' m : ℕ, ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-β₂)) * n ^ (2 - β₁) := by
    intro n hn
    let f1 : ℕ × ℕ → ℝ := fun lm ↦
      if lm.1 ∈ Finset.Icc 0 ⌊n⌋₊ then
        ((lm.1 : ℝ) + 1 / 2) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (-β₁) *
          (if n < ((lm.1 + r₁ : ℕ) : ℝ) * ((lm.2 + r₂ : ℕ) : ℝ) ^ γ then
            ((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-β₂) else 0)
      else 0
    let gl : ℕ → ℝ := fun l ↦
      if n < ((l + r₁ : ℕ) : ℝ) then ((l : ℝ) + 1 / 2) * ((l + r₁ : ℕ) : ℝ) ^ (-β₁) else 0
    let gm : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-β₂)
    have hgm_nn : ∀ m, 0 ≤ gm m := fun _ ↦ by dsimp [gm]; positivity
    have hgl_sum : Summable gl := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp [gl]; split_ifs <;> positivity)
        (fun l ↦ ?_) (Real.summable_nat_add_rpow_of_lt_neg_one hα1 r₁ hr₁)
      dsimp [gl]
      split_ifs
      · have hpos : (0 : ℝ) < ((l + r₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < l + r₁)
        have hle : (l : ℝ) + 1 / 2 ≤ ((l + r₁ : ℕ) : ℝ) := by
          push_cast; linarith [show (1 : ℝ) ≤ r₁ by exact_mod_cast hr₁]
        calc ((l : ℝ) + 1 / 2) * ((l + r₁ : ℕ) : ℝ) ^ (-β₁)
            ≤ ((l + r₁ : ℕ) : ℝ) * ((l + r₁ : ℕ) : ℝ) ^ (-β₁) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
          _ = ((l + r₁ : ℕ) : ℝ) ^ (1 - β₁) := by
              conv_lhs => lhs; rw [← Real.rpow_one (((l + r₁ : ℕ) : ℝ))]
              rw [← Real.rpow_add hpos, ← sub_eq_add_neg]
      · positivity
    have hf1_row : ∀ l ∈ Finset.Icc 0 ⌊n⌋₊,
        Summable (fun m : ℕ ↦ ((l : ℝ) + 1 / 2) * ((l + r₁ : ℕ) : ℝ) ^ (-β₁) *
          (if n < ((l + r₁ : ℕ) : ℝ) * ((m + r₂ : ℕ) : ℝ) ^ γ then gm m else 0)) := by
      intro l _
      refine (Summable.of_nonneg_of_le
        (fun m ↦ by split_ifs <;> [exact hgm_nn m; exact le_rfl])
        (fun m ↦ by split_ifs <;> [exact le_rfl; exact hgm_nn m]) hs_m_full).mul_left _
    obtain ⟨hf1_sum, hf1_eq⟩ := tsum_ite_mem_finset_fst hf1_row
    have hf2_sum : Summable (fun lm : ℕ × ℕ ↦ gl lm.1 * gm lm.2) :=
      hgl_sum.mul_of_nonneg hs_m_full (fun _ ↦ by dsimp [gl]; split_ifs <;> positivity) hgm_nn
    have hpt_le : ∀ lm : ℕ × ℕ,
        (if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
          ((lm.1 : ℝ) + 1 / 2) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (-β₁) * gm lm.2
        else 0) ≤ f1 lm + gl lm.1 * gm lm.2 := by
      rintro ⟨l, m⟩
      dsimp only [f1, gl]
      by_cases hnot : (l, m) ∉ Real.hyperbolicCrossShift r₁ r₂ n γ
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnot h]
        have hgt : n < ((l + r₁ : ℕ) : ℝ) * ((m + r₂ : ℕ) : ℝ) ^ γ := by
          by_contra hle
          push Not at hle
          exact hnot ((Real.mem_hyperbolicCrossShift_iff hr₁ hr₂ hγ).mpr hle)
        by_cases hl_in : l ∈ Finset.Icc 0 ⌊n⌋₊
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hl_in h,
            ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
          have h2_nn : 0 ≤ (if n < ((l + r₁ : ℕ) : ℝ) then
              ((l : ℝ) + 1 / 2) * ((l + r₁ : ℕ) : ℝ) ^ (-β₁) else 0) * gm m :=
            mul_nonneg (by split_ifs <;> positivity) (hgm_nn m)
          dsimp only [gm] at h2_nn ⊢
          linarith
        · have hl_gt : n < (l : ℝ) := by
            rw [Finset.mem_Icc, not_and_or] at hl_in
            rcases hl_in with h0 | hfl
            · exact absurd (Nat.zero_le l) h0
            · exact Nat.lt_of_floor_lt (not_le.mp hfl)
          have hL_gt : n < ((l + r₁ : ℕ) : ℝ) :=
            hl_gt.trans_le (by exact_mod_cast Nat.le_add_right l r₁)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl_in, zero_add,
            ite_eq_left_iff.mpr fun h ↦ absurd hL_gt h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        exact add_nonneg
          (by split_ifs
              · exact mul_nonneg (by positivity) (hgm_nn m)
              · exact mul_nonneg (by positivity) le_rfl
              · exact le_rfl)
          (mul_nonneg (by split_ifs <;> positivity) (hgm_nn m))
    have hlhs_sum : Summable (fun lm : ℕ × ℕ ↦
        if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
          ((lm.1 : ℝ) + 1 / 2) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (-β₁) * gm lm.2
        else 0) :=
      Summable.of_nonneg_of_le
        (fun lm ↦ by
          by_cases hnot : lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnot h]
            exact mul_nonneg (by positivity) (hgm_nn lm.2)
          · simp [hnot]) hpt_le (hf1_sum.add hf2_sum)
    have htsum1 : ∑' lm : ℕ × ℕ, f1 lm =
        ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l : ℝ) + 1 / 2) * ((l + r₁ : ℕ) : ℝ) ^ (-β₁) *
          (∑' m : ℕ, if n < ((l + r₁ : ℕ) : ℝ) * ((m + r₂ : ℕ) : ℝ) ^ γ then gm m else 0) := by
      rw [hf1_eq]
      exact Finset.sum_congr rfl fun l _ ↦ tsum_mul_left
    have htsum2 : ∑' lm : ℕ × ℕ, gl lm.1 * gm lm.2 ≤
        (C_tail * ∑' m : ℕ, gm m) * n ^ (2 - β₁) := by
      rw [(hgl_sum.tsum_mul_tsum hs_m_full hf2_sum).symm]
      have hgl_bd : ∑' l : ℕ, gl l ≤ C_tail * n ^ (2 - β₁) := by
        have h1 := htail_l n (by linarith)
        simpa [gl, show (1 - β₁) - 1 = -β₁ by ring, show (1 - β₁) + 1 = 2 - β₁ by ring] using h1
      calc (∑' l : ℕ, gl l) * (∑' m : ℕ, gm m)
          ≤ (C_tail * n ^ (2 - β₁)) * (∑' m : ℕ, gm m) :=
            mul_le_mul_of_nonneg_right hgl_bd (tsum_nonneg hgm_nn)
        _ = (C_tail * ∑' m : ℕ, gm m) * n ^ (2 - β₁) := by ring
    calc _ ≤ ∑' lm : ℕ × ℕ, (f1 lm + gl lm.1 * gm lm.2) :=
          hlhs_sum.tsum_le_tsum hpt_le (hf1_sum.add hf2_sum)
      _ = (∑' lm : ℕ × ℕ, f1 lm) + (∑' lm : ℕ × ℕ, gl lm.1 * gm lm.2) :=
          hf1_sum.tsum_add hf2_sum
      _ ≤ _ := by rw [htsum1]; exact add_le_add le_rfl htsum2
  refine ⟨fun hθ ↦ ?_, fun hθ ↦ ?_⟩
  · obtain ⟨C₁, hC₁, hbd1⟩ :=
      Real.sum_Icc_mul_tsum_ite_hyperbolic_le hr₁ hr₂ (by linarith) hβ₂ hθ
    refine ⟨C₁ + C_tail * ∑' m : ℕ, ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-β₂),
      by positivity, fun n hn ↦ ?_⟩
    calc _ ≤ _ := hsplit_n n hn
      _ ≤ C₁ * n ^ (2 - β₁) +
            (C_tail * ∑' m : ℕ, ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-β₂)) * n ^ (2 - β₁) :=
          add_le_add (hbd1 n hn) le_rfl
      _ = _ := by ring
  · obtain ⟨C₁, hC₁, hbd1⟩ :=
      Real.sum_Icc_mul_tsum_ite_hyperbolic_le_log hr₁ hr₂ (by linarith) hβ₂ hθ
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨C₁ + (C_tail * ∑' m : ℕ, ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-β₂)) *
        (Real.log 2) ^ (-1 : ℝ), by positivity, fun n hn ↦ ?_⟩
    have h1_log : (1 : ℝ) ≤ (Real.log 2) ^ (-1 : ℝ) * Real.log n := by
      simpa using rpow_log_le_of_le (β := 0) (α := 1) zero_le_one hn
    calc _ ≤ _ := hsplit_n n hn
      _ ≤ C₁ * n ^ (2 - β₁) * Real.log n +
            (C_tail * ∑' m : ℕ, ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-β₂)) *
              n ^ (2 - β₁) * ((Real.log 2) ^ (-1 : ℝ) * Real.log n) := by
          refine add_le_add (hbd1 n hn) ?_
          exact le_mul_of_one_le_right (by positivity) h1_log
      _ = _ := by ring

lemma shift_2A_bound {r₁ r₂ : ℕ} {s μ γ : ℝ} (_hs : 1 ≤ s) (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (_hr : r₂ ≤ r₁) (_hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) (hγ : 1 ≤ γ) :
    let β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
    let β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
    let b := γ * β₁ - β₂ + 1
    ((b < -1 ∨ (-1 < b ∧ -1 < 1 - β₁ + (β₂ - 2) / γ)) →
      ∃ C > 0, ∀ n : ℝ, 2 ≤ n →
        n ^ (-β₁) *
          (∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
            ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) *
              ((lm.2 + r₂ : ℕ) : ℝ) ^ (b - 1))) ≤ C * n ^ (2 - β₁)) ∧
    ((b = -1 ∨ (-1 < b ∧ 1 - β₁ + (β₂ - 2) / γ = -1)) →
      ∃ C > 0, ∀ n : ℝ, 2 ≤ n →
        n ^ (-β₁) *
          (∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
            ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) *
              ((lm.2 + r₂ : ℕ) : ℝ) ^ (b - 1))) ≤ C * n ^ (2 - β₁) * Real.log n) := by
  intro β₁ β₂ b
  have hγ_pos : 0 < γ := by linarith
  have hθ_eq : 1 + (0 : ℝ) - (b + 1) / γ = 1 - β₁ + (β₂ - 2) / γ := by
    dsimp [b]; field_simp [hγ_pos.ne']; ring
  refine ⟨?_, ?_⟩
  · rintro (hb | ⟨hb, hθ⟩)
    · obtain ⟨C, hC, hbd⟩ :=
        Real.sum_hyperbolicCrossShift_mul_add_half_le_of_lt_neg_one r₁ hr₂ γ hb
      refine ⟨C, hC, fun n hn ↦ ?_⟩
      have hn_pos : 0 < n := by linarith
      calc n ^ (-β₁) * _ ≤ n ^ (-β₁) * (C * n ^ 2) :=
            mul_le_mul_of_nonneg_left (hbd n hn) (by positivity)
        _ = C * (n ^ (-β₁) * n ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
        _ = C * n ^ (2 - β₁) := by rw [← Real.rpow_add hn_pos, show -β₁ + 2 = 2 - β₁ by ring]
    · obtain ⟨C, hC, hbd⟩ :=
        Real.sum_hyperbolicCrossShift_mul_add_half_le_of_neg_one_lt hr₁ hr₂ hγ_pos hb
          (hθ_eq ▸ hθ)
      refine ⟨C, hC, fun n hn ↦ ?_⟩
      have hn_pos : 0 < n := by linarith
      have h1 : ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
          ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (b - 1)) ≤
          C * n ^ (2 : ℝ) := by
        simpa [Real.rpow_zero, mul_one, add_zero] using hbd n hn
      calc n ^ (-β₁) * _ ≤ n ^ (-β₁) * (C * n ^ (2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C * (n ^ (-β₁) * n ^ (2 : ℝ)) := by ring
        _ = C * n ^ (2 - β₁) := by rw [← Real.rpow_add hn_pos, show -β₁ + 2 = 2 - β₁ by ring]
  · rintro (hb | ⟨hb, hθ⟩)
    · obtain ⟨C, hC, hbd⟩ :=
        Real.sum_hyperbolicCrossShift_mul_add_half_le_of_eq_neg_one r₁ hr₂ γ
      refine ⟨C, hC, fun n hn ↦ ?_⟩
      have hn_pos : 0 < n := by linarith
      have hb2 : b - 1 = -2 := by linarith
      rw [hb2]
      calc n ^ (-β₁) * _ ≤ n ^ (-β₁) * (C * n ^ 2 * Real.log n) :=
            mul_le_mul_of_nonneg_left (hbd n hn) (by positivity)
        _ = C * (n ^ (-β₁) * n ^ (2 : ℝ)) * Real.log n := by rw [Real.rpow_two]; ring
        _ = C * n ^ (2 - β₁) * Real.log n := by
            rw [← Real.rpow_add hn_pos, show -β₁ + 2 = 2 - β₁ by ring]
    · obtain ⟨C, hC, hbd⟩ :=
        Real.sum_hyperbolicCrossShift_mul_add_half_le_log_of_neg_one_lt hr₁ hr₂ hγ_pos hb
          (hθ_eq ▸ hθ)
      refine ⟨C, hC, fun n hn ↦ ?_⟩
      have hn_pos : 0 < n := by linarith
      have h1 : ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
          ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (b - 1)) ≤
          C * n ^ (2 : ℝ) * Real.log n := by
        simpa [Real.rpow_zero, mul_one, add_zero] using hbd n hn
      calc n ^ (-β₁) * _ ≤ n ^ (-β₁) * (C * n ^ (2 : ℝ) * Real.log n) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C * (n ^ (-β₁) * n ^ (2 : ℝ)) * Real.log n := by ring
        _ = C * n ^ (2 - β₁) * Real.log n := by
            rw [← Real.rpow_add hn_pos, show -β₁ + 2 = 2 - β₁ by ring]


end Papers.arxiv_2309_09710
