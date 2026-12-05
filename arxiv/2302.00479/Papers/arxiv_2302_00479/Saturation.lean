module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satvik Saha, Sohom Gupta, Sayan Dutta,
   Sourin Chatterjee, "Characterising Solutions of Anomalous Cancellation", arXiv:2302.00479
   (v1), https://arxiv.org/abs/2302.00479v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2302_00479.Structure

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic Solution-Count Bound, Saturation Point, and Base-10 Generating Solutions

This module formalizes the `(B - 2) * (B - 3) / 2` upper bound on the number of `P*_k` anomalous
cancellation solutions in base `B`, the logarithmic saturation threshold beyond which all `P*_k`
solutions arise by middle-digit extension from `P*_{k - 1}`, the resulting stabilization of
solution counts, and the concrete base-`10` generating solutions.

## Main declarations

- `card_solutionsPStar_le`, `card_solutionsPStar_le_rat`: for `2 ≤ B` and `1 ≤ k`,
  `(solutionsPStar B k).card` is at most `(B - 2) * (B - 3) / 2`.
- `exists_extendNumber_of_ge_saturationPoint`: for `k ≥ max 5 (2 * log_2 (B - 1) + 2)`, every
  `N ∈ solutionsPStar B k` is `extendNumber B (k - 1) N'` for some `N' ∈ solutionsPStar B (k - 1)`.
- `card_solutionsPStar_eq_pred_of_ge_saturationPoint`,
  `card_solutionsPStar_eq_of_ge_saturationPoint`,
  `card_solutionsPStar_eq_of_ge_saturationPoint_real`: stabilization of
  `(solutionsPStar B k).card` beyond `max 5 (2 * log_2 (B - 1) + 2)`.
- `mem_265_solutionsPStar`, `mem_195_solutionsPStar`, `mem_498_solutionsPStar`,
  `mem_21775_solutionsPStar`, `mem_24996_solutionsPStar`, `mem_1249992_solutionsPStar`,
  `mem_340277776_solutionsPStar`, `mem_solutionsPStar_ten_iff`, `card_solutionsPStar_ten`:
  complete classification of all `P*_k` solutions in base `10` as iterated extensions of the
  eight generating solutions (together with `mem_164_solutionsPStar` in `Basic.lean`).

## Source correspondence

Formalizes `sn-article.tex` (`arXiv:2302.00479v1`):
- Proposition  (`sn-article.tex:321-330`) —
  `card_solutionsPStar_le`, `card_solutionsPStar_le_rat`
- Base-`10` generating list (`sn-article.tex:335-346`) — `mem_265_solutionsPStar`,
  `mem_195_solutionsPStar`, `mem_498_solutionsPStar`, `mem_21775_solutionsPStar`,
  `mem_24996_solutionsPStar`, `mem_1249992_solutionsPStar`, `mem_340277776_solutionsPStar`,
  `mem_solutionsPStar_ten_iff`, `card_solutionsPStar_ten`
- Theorem  and Appendix proof (`sn-article.tex:350-355`,
  `836-911`) — `exists_extendNumber_of_ge_saturationPoint`,
  `card_solutionsPStar_eq_pred_of_ge_saturationPoint`,
  `card_solutionsPStar_eq_of_ge_saturationPoint`,
  `card_solutionsPStar_eq_of_ge_saturationPoint_real`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00479

/-! ### Quadratic Upper Bound on Solution Counts -/

private lemma two_mul_sum_Ico_sub_two (B : ℕ) :
    2 * ∑ b ∈ Finset.Ico 3 B, (b - 2) = (B - 2) * (B - 3) := by
  induction B with
  | zero => simp
  | succ B ih =>
    by_cases h3 : 3 ≤ B
    · rw [Finset.sum_Ico_succ_top h3, Nat.mul_add, ih]
      set m := B - 3
      have hB : B = m + 3 := by omega
      rw [hB]
      simp only [show m + 3 - 2 = m + 1 by omega,
        show m + 3 + 1 - 2 = m + 2 by omega, show m + 3 + 1 - 3 = m + 1 by omega]
      ring
    · have hle : B + 1 ≤ 3 := by omega
      rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, Nat.mul_zero,
        Nat.sub_eq_zero_of_le hle, Nat.mul_zero]

private lemma card_generatingPairs (B : ℕ) :
    ((Finset.Ico 3 B).biUnion fun b ↦ (Finset.Ico 2 b).image (fun ck ↦ (b, ck))).card =
      (B - 2) * (B - 3) / 2 := by
  rw [Finset.card_biUnion]
  · have hsum :
        (∑ b ∈ Finset.Ico 3 B, ((Finset.Ico 2 b).image (fun ck ↦ (b, ck))).card) =
          ∑ b ∈ Finset.Ico 3 B, (b - 2) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Nat.card_Ico]
    rw [hsum, ← two_mul_sum_Ico_sub_two B, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  · intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- For any base `2 ≤ B` and block length `1 ≤ k`, there are at most `(B - 2) * (B - 3) / 2`
solutions of `P*_k`. -/
theorem card_solutionsPStar_le {B k : ℕ} (hB : 2 ≤ B) (hk : 1 ≤ k) :
    (solutionsPStar B k).card ≤ (B - 2) * (B - 3) / 2 := by
  let S : Finset (ℕ × ℕ) :=
    (Finset.Ico 3 B).biUnion fun b ↦ (Finset.Ico 2 b).image (fun ck ↦ (b, ck))
  let f : ℕ → ℕ × ℕ := fun N ↦ ((N / B ^ k) % B, (N % B ^ k) % B)
  have hcard : (solutionsPStar B k).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn f
    · intro N hN
      have hp := (mem_solutionsPStar_iff.mp hN).2
      obtain ⟨_, _, hck_lt_b, hck_gt1, _, _⟩ := structure_theorem hp
      rw [blockDigit_last hk] at hck_lt_b hck_gt1
      have hb_lt : (N / B ^ k) % B < B := Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_two hB)
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨(N / B ^ k) % B, Finset.mem_Ico.mpr ⟨by omega, hb_lt⟩, ?_⟩
      rw [Finset.mem_image]
      exact ⟨(N % B ^ k) % B, Finset.mem_Ico.mpr ⟨by omega, hck_lt_b⟩, rfl⟩
    · intro N₁ hN₁ N₂ hN₂ hEq
      have hp₁ := (mem_solutionsPStar_iff.mp hN₁).2
      have hp₂ := (mem_solutionsPStar_iff.mp hN₂).2
      rcases Prod.mk.inj hEq with ⟨hb_eq, hck_eq⟩
      obtain ⟨_, hc₁_eq, _, ha₁_eq⟩ := blocks_closed_form hp₁
      obtain ⟨_, hc₂_eq, _, ha₂_eq⟩ := blocks_closed_form hp₂
      have hc_eq : N₁ % B ^ k = N₂ % B ^ k := by
        rw [hc₁_eq, hc₂_eq, hb_eq, hck_eq]
      have ha_eq : N₁ / B ^ (k + 1) = N₂ / B ^ (k + 1) := by
        rw [ha₁_eq, ha₂_eq, hb_eq, hck_eq]
      rw [eq_concatBlocks_of_mem_solutionsPStar hN₁, eq_concatBlocks_of_mem_solutionsPStar hN₂,
        ha_eq, hb_eq, hc_eq]
  simpa [S, card_generatingPairs] using hcard

/-- Rational-valued quadratic upper bound on `(solutionsPStar B k).card`: for `2 ≤ B` and `1 ≤ k`,
`((solutionsPStar B k).card : ℚ) ≤ ((B : ℚ) - 2) * ((B : ℚ) - 3) / 2`. -/
theorem card_solutionsPStar_le_rat {B k : ℕ} (hB : 2 ≤ B) (hk : 1 ≤ k) :
    ((solutionsPStar B k).card : ℚ) ≤ ((B : ℚ) - 2) * ((B : ℚ) - 3) / 2 := by
  rcases eq_or_lt_of_le hB with rfl | hB3
  · rw [(even_base_two_solutions_empty k).1]
    norm_num
  · have h3 : 3 ≤ B := hB3
    have hnat := card_solutionsPStar_le hB hk
    have h2mul : 2 * (solutionsPStar B k).card ≤ (B - 2) * (B - 3) := by omega
    have hq : (2 : ℚ) * (solutionsPStar B k).card ≤ ((B - 2 : ℕ) : ℚ) * ((B - 3 : ℕ) : ℚ) := by
      exact_mod_cast h2mul
    rw [Nat.cast_sub (by omega : 2 ≤ B), Nat.cast_sub h3] at hq
    norm_num at hq ⊢
    linarith

/-! ### Logarithmic Saturation Point and Stabilization of Solution Counts -/

private lemma denominator_lt_sub_one_sq {B b ck : ℕ} (hB4 : 4 ≤ B) (hb_lt : b < B)
    (hck_gt1 : 1 < ck) (hck_lt_b : ck < b) :
    b * B - (B - 1) * ck < (B - 1) ^ 2 := by
  have hle : (B - 1) * ck ≤ b * B := by
    have : (B - 1) * ck ≤ B * b := Nat.mul_le_mul (Nat.sub_le _ _) hck_lt_b.le
    linarith
  have hB1 : 1 ≤ B := by omega
  zify [hB1, hle]
  have hb_z : (b : ℤ) ≤ (B : ℤ) - 1 := by omega
  have hck_z : (2 : ℤ) ≤ ck := by exact_mod_cast hck_gt1
  have hB4_z : (4 : ℤ) ≤ B := by exact_mod_cast hB4
  nlinarith

private lemma saturation_not_dvd_contradiction {B k b ck D : ℕ} (hB4 : 4 ≤ B) (hk2 : 2 ≤ k)
    (hk_log : 2 * Real.logb 2 (B - 1) + 2 ≤ (k : ℝ)) (hb_lt : b < B)
    (hck_gt1 : 1 < ck) (hck_lt_b : ck < b) (hD_eq : D = b * B - (B - 1) * ck)
    (hD_pos : 0 < D) (hdvd_k : D ∣ b * ck * B ^ (k - 1))
    (hndvd : ¬ D ∣ b * ck * B ^ (k - 2)) : False := by
  have hbck_ne : b * ck ≠ 0 := by
    have : 0 < b * ck := Nat.mul_pos (by omega) (by omega)
    omega
  have hBm_ne : B ^ (k - 1) ≠ 0 := pow_ne_zero _ (by omega)
  have hBm1_ne : B ^ (k - 2) ≠ 0 := pow_ne_zero _ (by omega)
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hall :=
    (Nat.factorization_prime_le_iff_dvd hD_ne (mul_ne_zero hbck_ne hBm_ne)).mpr hdvd_k
  have hnot :
      ¬ ∀ p : ℕ, p.Prime → D.factorization p ≤ (b * ck * B ^ (k - 2)).factorization p :=
    mt (Nat.factorization_prime_le_iff_dvd hD_ne (mul_ne_zero hbck_ne hBm1_ne)).mp hndvd
  push Not at hnot
  obtain ⟨p, hp_prime, hgt⟩ := hnot
  have hle := hall p hp_prime
  rw [Nat.factorization_mul hbck_ne hBm1_ne, Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul] at hgt
  rw [Nat.factorization_mul hbck_ne hBm_ne, Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul] at hle
  set α := B.factorization p
  set β := (b * ck).factorization p
  set γ := D.factorization p
  have hk_split : (k - 1) * α = (k - 2) * α + α := by
    have : k - 1 = (k - 2) + 1 := by omega
    rw [this, Nat.add_mul, Nat.one_mul]
  have hα_pos : 1 ≤ α := by omega
  have hk2_le : k - 2 ≤ β + (k - 2) * α := by
    have : k - 2 ≤ (k - 2) * α := Nat.le_mul_of_pos_right (k - 2) hα_pos
    omega
  have hp_dvd_D : p ^ γ ∣ D :=
    (hp_prime.pow_dvd_iff_le_factorization hD_ne).mpr le_rfl
  have hD_lt : D < (B - 1) ^ 2 := by
    rw [hD_eq]
    exact denominator_lt_sub_one_sq hB4 hb_lt hck_gt1 hck_lt_b
  have hpow_lt : 2 ^ (k - 2) < (B - 1) ^ 2 := by
    calc 2 ^ (k - 2)
        ≤ 2 ^ (β + (k - 2) * α) := Nat.pow_le_pow_right (by decide) hk2_le
      _ ≤ p ^ (β + (k - 2) * α) := Nat.pow_le_pow_left hp_prime.two_le _
      _ < p ^ γ := (Nat.pow_lt_pow_iff_right hp_prime.one_lt).mpr hgt
      _ ≤ D := Nat.le_of_dvd hD_pos hp_dvd_D
      _ < (B - 1) ^ 2 := hD_lt
  have hpow_real : (2 : ℝ) ^ (k - 2) < ((B : ℝ) - 1) ^ 2 := by
    have hcast : (((B - 1) ^ 2 : ℕ) : ℝ) = ((B : ℝ) - 1) ^ 2 := by
      rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hpow_lt
  have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hpow_real
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow,
    Nat.cast_sub hk2] at hlog
  norm_num at hlog
  linarith

private lemma closed_form_scaled_identity {B m x b ck D : ℕ} (hB : 2 ≤ B)
    (hck_lt_b : ck < b) (hD_eq : D = b * B - (B - 1) * ck) (hdvd : D ∣ b * ck * B ^ m)
    (hx_eq : x = b * Nat.repunit B m + (b * ck * B ^ m) / D) :
    ((B : ℤ) - 1) * D * x = (b : ℤ) ^ 2 * B * (B : ℤ) ^ m - b * D := by
  have hB1 : 1 ≤ B := by omega
  have hpow_ge : 1 ≤ B ^ m := Nat.one_le_pow m B (by omega)
  have hrep : (B - 1) * Nat.repunit B m = B ^ m - 1 := Nat.sub_one_mul_repunit B m
  have hrz : ((B : ℤ) - 1) * Nat.repunit B m = (B : ℤ) ^ m - 1 := by
    zify [hB1, hpow_ge] at hrep
    exact hrep
  have hle_D : (B - 1) * ck ≤ b * B := by
    have : (B - 1) * ck ≤ B * b := Nat.mul_le_mul (Nat.sub_le _ _) hck_lt_b.le
    linarith
  have hDz : (D : ℤ) = (b : ℤ) * B - ((B : ℤ) - 1) * ck := by
    rw [hD_eq]; zify [hB1, hle_D]
  have hxD_nat : x * D = b * Nat.repunit B m * D + b * ck * B ^ m := by
    rw [hx_eq, Nat.add_mul, Nat.div_mul_cancel hdvd]
  have hxDz : (x : ℤ) * D = (b : ℤ) * Nat.repunit B m * D + (b : ℤ) * ck * (B : ℤ) ^ m := by
    exact_mod_cast hxD_nat
  calc ((B : ℤ) - 1) * D * x
      = ((B : ℤ) - 1) * ((x : ℤ) * D) := by ring
    _ = (b : ℤ) * D * (((B : ℤ) - 1) * Nat.repunit B m) +
          ((B : ℤ) - 1) * ck * b * (B : ℤ) ^ m := by
        rw [hxDz]; ring
    _ = (b : ℤ) * D * ((B : ℤ) ^ m - 1) + ((B : ℤ) - 1) * ck * b * (B : ℤ) ^ m := by
        rw [hrz]
    _ = (b : ℤ) * ((D : ℤ) + ((B : ℤ) - 1) * ck) * (B : ℤ) ^ m - b * D := by ring
    _ = (b : ℤ) ^ 2 * B * (B : ℤ) ^ m - b * D := by
        rw [hDz]; ring

private lemma saturation_small_block_contradiction {B k a a' b ck D : ℕ} (hB4 : 4 ≤ B)
    (hk5 : 5 ≤ k) (hb_pos : 0 < b) (hb_lt : b < B) (hck_gt1 : 1 < ck) (hck_lt_b : ck < b)
    (hD_eq : D = b * B - (B - 1) * ck) (hD_pos : 0 < D)
    (hdvd_k : D ∣ b * ck * B ^ (k - 1)) (hdvd_m : D ∣ b * ck * B ^ (k - 2))
    (ha_eq : a = b * Nat.repunit B (k - 1) + (b * ck * B ^ (k - 1)) / D)
    (ha_ge : B ^ (k - 1) ≤ a)
    (ha'_eq : a' = b * Nat.repunit B (k - 2) + (b * ck * B ^ (k - 2)) / D)
    (ha'_lt : a' < B ^ (k - 2)) : False := by
  have hB2 : 2 ≤ B := by omega
  have hid_a := closed_form_scaled_identity hB2 hck_lt_b hD_eq hdvd_k ha_eq
  have hid_a' := closed_form_scaled_identity hB2 hck_lt_b hD_eq hdvd_m ha'_eq
  have hBm1_pos : (0 : ℤ) < (B : ℤ) - 1 := by
    have : (4 : ℤ) ≤ B := by exact_mod_cast hB4
    linarith
  have hD_zpos : (0 : ℤ) < D := by exact_mod_cast hD_pos
  have hb_zpos : (0 : ℤ) < b := by exact_mod_cast hb_pos
  have ha_zge : (B : ℤ) ^ (k - 1) ≤ a := by exact_mod_cast ha_ge
  have ha'_zlt : (a' : ℤ) < (B : ℤ) ^ (k - 2) := by exact_mod_cast ha'_lt
  have hpow_pos : (0 : ℤ) < (B : ℤ) ^ (k - 1) := by positivity
  have hpow2_nonneg : (0 : ℤ) ≤ (B : ℤ) ^ (k - 2) := by positivity
  have hcoef_pos : (1 : ℤ) ≤ (b : ℤ) ^ 2 * B - ((B : ℤ) - 1) * D := by
    have h1 : ((B : ℤ) - 1) * D * (B : ℤ) ^ (k - 1) ≤ ((B : ℤ) - 1) * D * a := by
      have : (0 : ℤ) ≤ ((B : ℤ) - 1) * D := by positivity
      exact mul_le_mul_of_nonneg_left ha_zge this
    have h2 : ((B : ℤ) - 1) * D * (B : ℤ) ^ (k - 1) < (b : ℤ) ^ 2 * B * (B : ℤ) ^ (k - 1) := by
      have : (0 : ℤ) < (b : ℤ) * D := mul_pos hb_zpos hD_zpos
      linarith
    have h3 : ((B : ℤ) - 1) * D < (b : ℤ) ^ 2 * B := lt_of_mul_lt_mul_right h2 hpow_pos.le
    omega
  have hpow_lt_bD : (B : ℤ) ^ (k - 2) < (b : ℤ) * D := by
    have h1 : ((B : ℤ) - 1) * D * a' < ((B : ℤ) - 1) * D * (B : ℤ) ^ (k - 2) := by
      have : (0 : ℤ) < ((B : ℤ) - 1) * D := mul_pos hBm1_pos hD_zpos
      exact mul_lt_mul_of_pos_left ha'_zlt this
    have h2 :
        ((b : ℤ) ^ 2 * B - ((B : ℤ) - 1) * D) * (B : ℤ) ^ (k - 2) < (b : ℤ) * D := by
      linarith
    have h3 :
        1 * (B : ℤ) ^ (k - 2) ≤ ((b : ℤ) ^ 2 * B - ((B : ℤ) - 1) * D) * (B : ℤ) ^ (k - 2) :=
      mul_le_mul_of_nonneg_right hcoef_pos hpow2_nonneg
    linarith
  have hD_lt : D < (B - 1) ^ 2 := by
    rw [hD_eq]
    exact denominator_lt_sub_one_sq hB4 hb_lt hck_gt1 hck_lt_b
  have hbD_lt : b * D < (B - 1) ^ 3 := by
    have hb_le : b ≤ B - 1 := by omega
    calc b * D ≤ (B - 1) * D := Nat.mul_le_mul_right D hb_le
      _ < (B - 1) * (B - 1) ^ 2 := Nat.mul_lt_mul_of_pos_left hD_lt (by omega)
      _ = (B - 1) ^ 3 := by ring
  have hpow_nat : B ^ (k - 2) < b * D := by exact_mod_cast hpow_lt_bD
  have hpow_cube : (B - 1) ^ (k - 2) < (B - 1) ^ 3 := by
    calc (B - 1) ^ (k - 2) ≤ B ^ (k - 2) := Nat.pow_le_pow_left (Nat.sub_le B 1) _
      _ < b * D := hpow_nat
      _ < (B - 1) ^ 3 := hbD_lt
  have hk_lt : k - 2 < 3 := (Nat.pow_lt_pow_iff_right (by omega : 1 < B - 1)).mp hpow_cube
  omega

/-- Beyond the saturation point `max 5 (2 * Real.logb 2 (B - 1) + 2)`, every solution of `P*_k`
is the middle-digit extension `extendNumber B (k - 1) N'` of a solution of `P*_{k - 1}`. -/
theorem exists_extendNumber_of_ge_saturationPoint {B k : ℕ} (hB : 2 ≤ B)
    (hk_sat : max 5 (2 * Real.logb 2 (B - 1) + 2) ≤ (k : ℝ))
    {N : ℕ} (hN : N ∈ solutionsPStar B k) :
    ∃ N' ∈ solutionsPStar B (k - 1), N = extendNumber B (k - 1) N' := by
  have hk5 : 5 ≤ k := by exact_mod_cast le_of_max_le_left hk_sat
  have hk2 : 2 ≤ k := by omega
  have hk_log : 2 * Real.logb 2 (B - 1) + 2 ≤ (k : ℝ) := le_of_max_le_right hk_sat
  have hp := (mem_solutionsPStar_iff.mp hN).2
  have hN_eq := eq_concatBlocks_of_mem_solutionsPStar hN
  set a := N / B ^ (k + 1)
  set b := (N / B ^ k) % B
  set c := N % B ^ k
  obtain ⟨_, _, hck_lt_b, hck_gt1, _, _⟩ := structure_theorem hp
  rw [blockDigit_last hp.one_le_k] at hck_lt_b hck_gt1
  set ck := c % B
  have hB4 : 4 ≤ B := by have := hp.b_lt; omega
  obtain ⟨hD_pos, hc_eq, hdvd_k, ha_eq⟩ := blocks_closed_form hp
  set D := b * B - (B - 1) * ck
  by_cases hdvd_m : D ∣ b * ck * B ^ (k - 2)
  · set a' := b * Nat.repunit B (k - 2) + (b * ck * B ^ (k - 2)) / D
    by_cases ha'_ge : B ^ (k - 2) ≤ a'
    · set m := k - 1
      have hm1 : 1 ≤ m := by omega
      have hk_eq : m + 1 = k := by omega
      have hm_sub : m - 1 = k - 2 := by omega
      set c' := b * (B * Nat.repunit B (k - 2)) + ck
      have hext_a : extendLeft B a' b = a := by
        rw [extendLeft_def, ha_eq]
        have hrep_m : Nat.repunit B (k - 1) = 1 + B * Nat.repunit B (k - 2) := by
          rw [show k - 1 = (k - 2) + 1 by omega, Nat.repunit_succ']
        have hdiv_B : ((b * ck * B ^ (k - 2)) / D) * B = (b * ck * B ^ (k - 1)) / D := by
          have hmul : (((b * ck * B ^ (k - 2)) / D) * B) * D = b * ck * B ^ (k - 1) := by
            calc (((b * ck * B ^ (k - 2)) / D) * B) * D
                = ((b * ck * B ^ (k - 2)) / D * D) * B := by ring
              _ = b * ck * B ^ (k - 2) * B := by rw [Nat.div_mul_cancel hdvd_m]
              _ = b * ck * B ^ (k - 1) := by
                  rw [mul_assoc (b * ck), ← pow_succ, show k - 2 + 1 = k - 1 by omega]
          rw [← hmul, Nat.mul_div_cancel _ hD_pos]
        dsimp [a']
        calc (b * Nat.repunit B (k - 2) + (b * ck * B ^ (k - 2)) / D) * B + b
            = b * (1 + B * Nat.repunit B (k - 2)) + ((b * ck * B ^ (k - 2)) / D) * B := by ring
          _ = b * Nat.repunit B (k - 1) + (b * ck * B ^ (k - 1)) / D := by rw [hrep_m, hdiv_B]
      have hM_eq : (B ^ k - B) / (B - 1) = B * Nat.repunit B (k - 1) := by
        have hB1 : 1 ≤ B := by omega
        have hpow_ge : 1 ≤ B ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
        have hpow : B ^ k = B * B ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have hrep : (B - 1) * Nat.repunit B (k - 1) = B ^ (k - 1) - 1 :=
          Nat.sub_one_mul_repunit B (k - 1)
        have hnum : B ^ k - B = (B * Nat.repunit B (k - 1)) * (B - 1) := by
          zify [hB1, show B ≤ B ^ k by rw [hpow]; exact Nat.le_mul_of_pos_right B hpow_ge]
          have hrz : ((B : ℤ) - 1) * Nat.repunit B (k - 1) = (B : ℤ) ^ (k - 1) - 1 := by
            zify [hB1, hpow_ge] at hrep; exact hrep
          have hpowz : (B : ℤ) ^ k = (B : ℤ) * (B : ℤ) ^ (k - 1) := by exact_mod_cast hpow
          rw [hpowz]
          calc (B : ℤ) * (B : ℤ) ^ (k - 1) - B
              = (B : ℤ) * ((B : ℤ) ^ (k - 1) - 1) := by ring
            _ = (B : ℤ) * (((B : ℤ) - 1) * Nat.repunit B (k - 1)) := by rw [← hrz]
            _ = (B : ℤ) * Nat.repunit B (k - 1) * ((B : ℤ) - 1) := by ring
        rw [hnum, Nat.mul_div_cancel _ (by omega : 0 < B - 1)]
      have hext_c : extendRight B m b c' = c := by
        rw [extendRight_def, hc_eq, hM_eq]
        have hrep_m : Nat.repunit B (k - 1) = B ^ (k - 2) + Nat.repunit B (k - 2) := by
          rw [show k - 1 = (k - 2) + 1 by omega, Nat.repunit_succ]
        have hpow_m : B ^ m = B * B ^ (k - 2) := by
          rw [← pow_succ', show k - 2 + 1 = m by omega]
        dsimp [c']
        rw [hrep_m, hpow_m]
        ring
      have ha'_lt : a' < B ^ m := by
        have hlt : a' * B < B ^ m * B := by
          calc a' * B ≤ a' * B + b := Nat.le_add_right _ _
            _ = extendLeft B a' b := (extendLeft_def B a' b).symm
            _ = a := hext_a
            _ < B ^ k := hp.a_lt
            _ = B ^ m * B := by rw [← hk_eq, pow_succ]
        exact Nat.lt_of_mul_lt_mul_right hlt
      have hc'_lt : c' < B ^ m := by
        have hrep : (B - 1) * Nat.repunit B (k - 2) = B ^ (k - 2) - 1 :=
          Nat.sub_one_mul_repunit B (k - 2)
        have hpow_ge : 1 ≤ B ^ (k - 2) := Nat.one_le_pow _ _ (by omega)
        have hmul_le : b * Nat.repunit B (k - 2) ≤ B ^ (k - 2) - 1 := by
          calc b * Nat.repunit B (k - 2)
              ≤ (B - 1) * Nat.repunit B (k - 2) :=
                Nat.mul_le_mul_right _ (by have := hp.b_lt; omega)
            _ = B ^ (k - 2) - 1 := hrep
        have hpow_m : B ^ m = B * B ^ (k - 2) := by
          rw [← pow_succ', show k - 2 + 1 = m by omega]
        dsimp [c']
        calc b * (B * Nat.repunit B (k - 2)) + ck
            = B * (b * Nat.repunit B (k - 2)) + ck := by ring
          _ ≤ B * (B ^ (k - 2) - 1) + ck := by gcongr
          _ < B * (B ^ (k - 2) - 1) + B := by have := hp.b_lt; omega
          _ = B * B ^ (k - 2) := by
              zify [hpow_ge]; ring
          _ = B ^ m := hpow_m.symm
      refine ⟨concatBlocks B m a' b c', ?_, ?_⟩
      · have hext_N : extendNumber B m (concatBlocks B m a' b c') = N := by
          rw [extendNumber_concatBlocks hp.b_lt hc'_lt, hk_eq, hext_a, hext_c, ← hN_eq]
        exact (extendNumber_mem_solutionsPStar_iff hB hm1 ha'_lt hp.b_lt hc'_lt).mpr
          (hext_N ▸ hk_eq ▸ hN)
      · rw [extendNumber_concatBlocks hp.b_lt hc'_lt, hk_eq, hext_a, hext_c, ← hN_eq]
    · exact False.elim (saturation_small_block_contradiction hB4 hk5 hp.b_pos hp.b_lt hck_gt1
        hck_lt_b rfl hD_pos hdvd_k hdvd_m ha_eq hp.base_pow_le_a rfl (Nat.lt_of_not_le ha'_ge))
  · exact False.elim (saturation_not_dvd_contradiction hB4 hk2 hk_log hp.b_lt hck_gt1 hck_lt_b
      rfl hD_pos hdvd_k hdvd_m)

/-- Beyond the saturation point `max 5 (2 * Real.logb 2 (B - 1) + 2)`, the cardinality of
`solutionsPStar B k` equals that of `solutionsPStar B (k - 1)`. -/
theorem card_solutionsPStar_eq_pred_of_ge_saturationPoint {B k : ℕ} (hB : 2 ≤ B)
    (hk_sat : max 5 (2 * Real.logb 2 (B - 1) + 2) ≤ (k : ℝ)) :
    (solutionsPStar B k).card = (solutionsPStar B (k - 1)).card := by
  classical
  have hk5 : 5 ≤ k := by exact_mod_cast le_of_max_le_left hk_sat
  apply le_antisymm
  · have hsub : solutionsPStar B k ⊆ (solutionsPStar B (k - 1)).image (extendNumber B (k - 1)) := by
      intro N hN
      obtain ⟨N', hN', rfl⟩ := exists_extendNumber_of_ge_saturationPoint hB hk_sat hN
      exact Finset.mem_image_of_mem _ hN'
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  · have hle := card_solutionsPStar_le_succ (B := B) (k := k - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at hle

/-- For `2 ≤ B`, the number of solutions of `P*_k` is constant for all
`k ≥ ⌈max 5 (2 * Real.logb 2 (B - 1) + 2)⌉₊`. -/
theorem card_solutionsPStar_eq_of_ge_saturationPoint {B k : ℕ} (hB : 2 ≤ B)
    (hk : ⌈max 5 (2 * Real.logb 2 (B - 1) + 2)⌉₊ ≤ k) :
    (solutionsPStar B k).card =
      (solutionsPStar B ⌈max 5 (2 * Real.logb 2 (B - 1) + 2)⌉₊).card := by
  set K := ⌈max 5 (2 * Real.logb 2 (B - 1) + 2)⌉₊
  have hK_real : max 5 (2 * Real.logb 2 (B - 1) + 2) ≤ (K : ℝ) := Nat.le_ceil _
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp
  | succ d ih =>
    have hsat : max 5 (2 * Real.logb 2 (B - 1) + 2) ≤ ((K + (d + 1) : ℕ) : ℝ) := by
      refine hK_real.trans ?_
      exact_mod_cast Nat.le_add_right K (d + 1)
    rw [card_solutionsPStar_eq_pred_of_ge_saturationPoint hB hsat,
      show K + (d + 1) - 1 = K + d by omega, ih (Nat.le_add_right K d)]

/-- Real-inequality form of solution-count stabilization: for `2 ≤ B`, any `k₁, k₂ : ℕ` above
`max 5 (2 * Real.logb 2 (B - 1) + 2)` have equal `(solutionsPStar B ·).card`. -/
theorem card_solutionsPStar_eq_of_ge_saturationPoint_real {B k₁ k₂ : ℕ} (hB : 2 ≤ B)
    (hk₁ : max 5 (2 * Real.logb 2 (B - 1) + 2) ≤ (k₁ : ℝ))
    (hk₂ : max 5 (2 * Real.logb 2 (B - 1) + 2) ≤ (k₂ : ℝ)) :
    (solutionsPStar B k₁).card = (solutionsPStar B k₂).card := by
  have hc₁ : ⌈max 5 (2 * Real.logb 2 (B - 1) + 2)⌉₊ ≤ k₁ := Nat.ceil_le.mpr hk₁
  have hc₂ : ⌈max 5 (2 * Real.logb 2 (B - 1) + 2)⌉₊ ≤ k₂ := Nat.ceil_le.mpr hk₂
  rw [card_solutionsPStar_eq_of_ge_saturationPoint hB hc₁,
    card_solutionsPStar_eq_of_ge_saturationPoint hB hc₂]

/-! ### Concrete Base-10 Generating Solutions -/

private lemma mem_solutionsPStar_of_blocks {B k a b c N : ℕ}
    (hB : 2 ≤ B) (hk : 1 ≤ k) (ha_ge : B ^ (k - 1) ≤ a) (ha_lt : a < B ^ k)
    (hb0 : b ≠ 0) (hb_lt : b < B) (hc0 : c ≠ 0) (hc_lt : c < B ^ k) (hac : a ≠ c)
    (heqn : (a * B + b) * c = a * (b * B ^ k + c))
    (hN : N = a * B ^ (k + 1) + b * B ^ k + c) :
    N ∈ solutionsPStar B k := by
  rw [hN, ← concatBlocks_def, concatBlocks_mem_solutionsPStar_iff hb_lt hc_lt,
    hasPropPStar_diag_iff, hasPropP_iff]
  exact ⟨⟨hB, hk, hk, ha_lt, hb_lt, hc_lt, heqn⟩, ha_ge, hb0, hc0, hac⟩

/-- Base-`10` generating solution `265` (`26 / 65 = 2 / 5`) in `solutionsPStar 10 1`. -/
theorem mem_265_solutionsPStar : 265 ∈ solutionsPStar 10 1 := by
  apply mem_solutionsPStar_of_blocks (a := 2) (b := 6) (c := 5) <;> norm_num

/-- Base-`10` generating solution `195` (`19 / 95 = 1 / 5`) in `solutionsPStar 10 1`. -/
theorem mem_195_solutionsPStar : 195 ∈ solutionsPStar 10 1 := by
  apply mem_solutionsPStar_of_blocks (a := 1) (b := 9) (c := 5) <;> norm_num

/-- Base-`10` generating solution `498` (`49 / 98 = 4 / 8`) in `solutionsPStar 10 1`. -/
theorem mem_498_solutionsPStar : 498 ∈ solutionsPStar 10 1 := by
  apply mem_solutionsPStar_of_blocks (a := 4) (b := 9) (c := 8) <;> norm_num

/-- Base-`10` generating solution `21775` (`217 / 775 = 21 / 75`) in `solutionsPStar 10 2`. -/
theorem mem_21775_solutionsPStar : 21775 ∈ solutionsPStar 10 2 := by
  apply mem_solutionsPStar_of_blocks (a := 21) (b := 7) (c := 75) <;> norm_num

/-- Base-`10` generating solution `24996` (`249 / 996 = 24 / 96`) in `solutionsPStar 10 2`. -/
theorem mem_24996_solutionsPStar : 24996 ∈ solutionsPStar 10 2 := by
  apply mem_solutionsPStar_of_blocks (a := 24) (b := 9) (c := 96) <;> norm_num

/-- Base-`10` generating solution `1249992` (`1249 / 9992 = 124 / 992`) in `solutionsPStar 10 3`. -/
theorem mem_1249992_solutionsPStar : 1249992 ∈ solutionsPStar 10 3 := by
  apply mem_solutionsPStar_of_blocks (a := 124) (b := 9) (c := 992) <;> norm_num

/-- Base-`10` generating solution `340277776` (`34027 / 77776 = 3402 / 7776`) in
`solutionsPStar 10 4`. -/
theorem mem_340277776_solutionsPStar : 340277776 ∈ solutionsPStar 10 4 := by
  apply mem_solutionsPStar_of_blocks (a := 3402) (b := 7) (c := 7776) <;> norm_num

private lemma eq_of_mem_solutionsPStar_of_mid_last_eq {B k N₁ N₂ : ℕ}
    (hN₁ : N₁ ∈ solutionsPStar B k) (hN₂ : N₂ ∈ solutionsPStar B k)
    (hb : (N₁ / B ^ k) % B = (N₂ / B ^ k) % B)
    (hck : (N₁ % B ^ k) % B = (N₂ % B ^ k) % B) : N₁ = N₂ := by
  have hp₁ := (mem_solutionsPStar_iff.mp hN₁).2
  have hp₂ := (mem_solutionsPStar_iff.mp hN₂).2
  obtain ⟨_, hc₁_eq, _, ha₁_eq⟩ := blocks_closed_form hp₁
  obtain ⟨_, hc₂_eq, _, ha₂_eq⟩ := blocks_closed_form hp₂
  have hc_eq : N₁ % B ^ k = N₂ % B ^ k := by rw [hc₁_eq, hc₂_eq, hb, hck]
  have ha_eq : N₁ / B ^ (k + 1) = N₂ / B ^ (k + 1) := by rw [ha₁_eq, ha₂_eq, hb, hck]
  rw [eq_concatBlocks_of_mem_solutionsPStar hN₁, eq_concatBlocks_of_mem_solutionsPStar hN₂,
    ha_eq, hb, hc_eq]

private lemma mid_and_last_extendNumberIter {B k₀ m N₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hN₀ : N₀ ∈ solutionsPStar B k₀) :
    ((extendNumberIter B k₀ m N₀ / B ^ (k₀ + m)) % B = (N₀ / B ^ k₀) % B) ∧
      ((extendNumberIter B k₀ m N₀ % B ^ (k₀ + m)) % B = (N₀ % B ^ k₀) % B) := by
  induction m with
  | zero => simp
  | succ m ih =>
    set N := extendNumberIter B k₀ m N₀
    have hN : N ∈ solutionsPStar B (k₀ + m) := extendNumberIter_mem_solutionsPStar hk₀ hN₀
    have hp := (mem_solutionsPStar_iff.mp hN).2
    have hEq := eq_concatBlocks_of_mem_solutionsPStar hN
    set a := N / B ^ (k₀ + m + 1)
    set b := (N / B ^ (k₀ + m)) % B
    set c := N % B ^ (k₀ + m)
    have hc_ext : extendRight B (k₀ + m) b c < B ^ (k₀ + m + 1) := by
      rw [extendRight_def]
      calc b * B ^ (k₀ + m) + c < b * B ^ (k₀ + m) + B ^ (k₀ + m) := by have := hp.c_lt; omega
        _ = (b + 1) * B ^ (k₀ + m) := by ring
        _ ≤ B * B ^ (k₀ + m) := Nat.mul_le_mul_right _ hp.b_lt
        _ = B ^ (k₀ + m + 1) := (pow_succ' B (k₀ + m)).symm
    have hstep : extendNumberIter B k₀ (m + 1) N₀ =
        concatBlocks B (k₀ + m + 1) (extendLeft B a b) b (extendRight B (k₀ + m) b c) := by
      rw [extendNumberIter_succ]
      change extendNumber B (k₀ + m) N = _
      rw [hEq, extendNumber_concatBlocks hp.b_lt hp.c_lt]
    rw [show k₀ + (m + 1) = k₀ + m + 1 by omega, hstep, concatBlocks_mid hp.b_lt hc_ext,
      concatBlocks_mod_right hc_ext, extendRight_def]
    have hpow_dvd : B ∣ B ^ (k₀ + m) := dvd_pow_self B (by omega)
    obtain ⟨u, hu⟩ := hpow_dvd
    have hmod : (b * B ^ (k₀ + m) + c) % B = c % B := by
      rw [hu, show b * (B * u) + c = c + B * (b * u) by ring, Nat.add_mul_mod_self_left]
    rw [hmod]
    exact ih

private lemma eq_extendNumberIter_of_ten_digits {k k₀ N N₀ b₀ ck₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hle : k₀ ≤ k) (hN : N ∈ solutionsPStar 10 k) (hN₀ : N₀ ∈ solutionsPStar 10 k₀)
    (hb : (N / 10 ^ k) % 10 = b₀) (hck : (N % 10 ^ k) % 10 = ck₀)
    (hb₀ : (N₀ / 10 ^ k₀) % 10 = b₀) (hck₀ : (N₀ % 10 ^ k₀) % 10 = ck₀) :
    N = extendNumberIter 10 k₀ (k - k₀) N₀ := by
  have hmem := extendNumberIter_mem_solutionsPStar (m := k - k₀) hk₀ hN₀
  have hml := mid_and_last_extendNumberIter (m := k - k₀) hk₀ hN₀
  have hk_add : k₀ + (k - k₀) = k := Nat.add_sub_of_le hle
  rw [hk_add] at hmem hml
  exact eq_of_mem_solutionsPStar_of_mid_last_eq hN hmem (hb.trans (hb₀ ▸ hml.1.symm))
    (hck.trans (hck₀ ▸ hml.2.symm))

private lemma not_dvd_mul_ten_pow {D q m k : ℕ} (hqD : q ∣ D) (hcop : Nat.Coprime q 10)
    (hndvd : ¬ q ∣ m) : ¬ D ∣ m * 10 ^ (k - 1) := by
  intro hdvd
  exact hndvd ((hcop.pow_right (k - 1)).dvd_of_dvd_mul_right (dvd_trans hqD hdvd))

private lemma ten_small_block_false {k a b ck D : ℕ} (hb_pos : 0 < b) (hck_lt_b : ck < b)
    (hD_eq : D = b * 10 - 9 * ck) (hD_pos : 0 < D) (hdvd : D ∣ b * ck * 10 ^ (k - 1))
    (ha_eq : a = b * Nat.repunit 10 (k - 1) + (b * ck * 10 ^ (k - 1)) / D)
    (ha_ge : 10 ^ (k - 1) ≤ a) (hsmall : 10 * b ^ 2 ≤ 9 * D) : False := by
  have hid := closed_form_scaled_identity (by decide : 2 ≤ 10) hck_lt_b hD_eq hdvd ha_eq
  norm_num at hid
  have hDz : (0 : ℤ) < D := by exact_mod_cast hD_pos
  have hbz : (0 : ℤ) < b := by exact_mod_cast hb_pos
  have haz : (10 : ℤ) ^ (k - 1) ≤ a := by exact_mod_cast ha_ge
  have hsmz : (10 : ℤ) * (b : ℤ) ^ 2 ≤ 9 * D := by exact_mod_cast hsmall
  have hpz : (0 : ℤ) ≤ (10 : ℤ) ^ (k - 1) := by positivity
  have h1 : 9 * (D : ℤ) * (10 : ℤ) ^ (k - 1) ≤ 9 * (D : ℤ) * a :=
    mul_le_mul_of_nonneg_left haz (by positivity)
  have h2 : (b : ℤ) ^ 2 * 10 * (10 : ℤ) ^ (k - 1) ≤ (9 * (D : ℤ)) * (10 : ℤ) ^ (k - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hpz
  have hbD : (0 : ℤ) < (b : ℤ) * D := mul_pos hbz hDz
  linarith

/-- Complete classification of `P*_k` solutions in base `10`: for `1 ≤ k`, `N ∈ solutionsPStar 10 k`
if and only if `N` is an iterated middle-digit extension of one of the eight generating solutions
`164`, `265`, `195`, `498` (`k ≥ 1`), `21775`, `24996` (`k ≥ 2`), `1249992` (`k ≥ 3`), or
`340277776` (`k ≥ 4`). -/
theorem mem_solutionsPStar_ten_iff {k N : ℕ} (hk : 1 ≤ k) :
    N ∈ solutionsPStar 10 k ↔
      N = extendNumberIter 10 1 (k - 1) 164 ∨
      N = extendNumberIter 10 1 (k - 1) 265 ∨
      N = extendNumberIter 10 1 (k - 1) 195 ∨
      N = extendNumberIter 10 1 (k - 1) 498 ∨
      (2 ≤ k ∧ N = extendNumberIter 10 2 (k - 2) 21775) ∨
      (2 ≤ k ∧ N = extendNumberIter 10 2 (k - 2) 24996) ∨
      (3 ≤ k ∧ N = extendNumberIter 10 3 (k - 3) 1249992) ∨
      (4 ≤ k ∧ N = extendNumberIter 10 4 (k - 4) 340277776) := by
  constructor
  · intro hN
    have hp := (mem_solutionsPStar_iff.mp hN).2
    obtain ⟨_, _, hck_lt_b, hck_gt1, hgcd_ck, _⟩ := structure_theorem hp
    rw [blockDigit_last hk] at hck_lt_b hck_gt1 hgcd_ck
    obtain ⟨hD_pos, _, hdvd_D, ha_eq⟩ := blocks_closed_form hp
    set a := N / 10 ^ (k + 1)
    set b := (N / 10 ^ k) % 10
    set c := N % 10 ^ k
    set ck := c % 10
    have hb_lt : b < 10 := hp.b_lt
    have ha_ge : 10 ^ (k - 1) ≤ a := hp.base_pow_le_a
    have hck_cases : ck = 2 ∨ ck = 4 ∨ ck = 5 ∨ ck = 6 ∨ ck = 8 := by
      have hck_lt10 : ck < 10 := lt_trans hck_lt_b hb_lt
      interval_cases ck <;> simp_all
    rcases hck_cases with hck | hck | hck | hck | hck
    · have hb_cases : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by omega
      rcases hb_cases with hb | hb | hb | hb | hb | hb | hb
      · exact False.elim (ten_small_block_false hp.b_pos hck_lt_b rfl hD_pos hdvd_D ha_eq ha_ge
          (by rw [hb, hck]; decide))
      · exact False.elim (ten_small_block_false hp.b_pos hck_lt_b rfl hD_pos hdvd_D ha_eq ha_ge
          (by rw [hb, hck]; decide))
      · exact False.elim (ten_small_block_false hp.b_pos hck_lt_b rfl hD_pos hdvd_D ha_eq ha_ge
          (by rw [hb, hck]; decide))
      · exact False.elim (ten_small_block_false hp.b_pos hck_lt_b rfl hD_pos hdvd_D ha_eq ha_ge
          (by rw [hb, hck]; decide))
      · rw [hb, hck] at hdvd_D
        exact False.elim (not_dvd_mul_ten_pow (q := 13) (by decide) (by decide) (by decide) hdvd_D)
      · rw [hb, hck] at hdvd_D
        exact False.elim (not_dvd_mul_ten_pow (q := 31) (by decide) (by decide) (by decide) hdvd_D)
      · by_cases hk3 : 3 ≤ k
        · right; right; right; right; right; right; left
          exact ⟨hk3, eq_extendNumberIter_of_ten_digits (by decide) hk3 hN
            mem_1249992_solutionsPStar hb hck (by decide) (by decide)⟩
        · have hk_cases : k = 1 ∨ k = 2 := by omega
          rcases hk_cases with rfl | rfl <;>
            { rw [hb, hck] at hdvd_D; exfalso; revert hdvd_D; decide }
    · have hb_cases : b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by omega
      rcases hb_cases with hb | hb | hb | hb | hb
      · rw [hb, hck] at hdvd_D
        exact False.elim (not_dvd_mul_ten_pow (q := 7) (by decide) (by decide) (by decide) hdvd_D)
      · left
        exact eq_extendNumberIter_of_ten_digits le_rfl hk hN mem_164_solutionsPStar hb hck
          (by decide) (by decide)
      · rw [hb, hck] at hdvd_D
        exact False.elim (not_dvd_mul_ten_pow (q := 17) (by decide) (by decide) (by decide) hdvd_D)
      · rw [hb, hck] at hdvd_D
        exact False.elim (not_dvd_mul_ten_pow (q := 11) (by decide) (by decide) (by decide) hdvd_D)
      · rw [hb, hck] at hdvd_D
        exact False.elim (not_dvd_mul_ten_pow (q := 27) (by decide) (by decide) (by decide) hdvd_D)
    · have hb_cases : b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by omega
      rcases hb_cases with hb | hb | hb | hb
      · right; left
        exact eq_extendNumberIter_of_ten_digits le_rfl hk hN mem_265_solutionsPStar hb hck
          (by decide) (by decide)
      · by_cases hk2 : 2 ≤ k
        · right; right; right; right; left
          exact ⟨hk2, eq_extendNumberIter_of_ten_digits (by decide) hk2 hN
            mem_21775_solutionsPStar hb hck (by decide) (by decide)⟩
        · have : k = 1 := by omega
          subst this; rw [hb, hck] at hdvd_D; exfalso; revert hdvd_D; decide
      · rw [hb, hck] at hdvd_D
        exact False.elim (not_dvd_mul_ten_pow (q := 7) (by decide) (by decide) (by decide) hdvd_D)
      · right; right; left
        exact eq_extendNumberIter_of_ten_digits le_rfl hk hN mem_195_solutionsPStar hb hck
          (by decide) (by decide)
    · have hb_cases : b = 7 ∨ b = 8 ∨ b = 9 := by omega
      rcases hb_cases with hb | hb | hb
      · by_cases hk4 : 4 ≤ k
        · right; right; right; right; right; right; right
          exact ⟨hk4, eq_extendNumberIter_of_ten_digits (by decide) hk4 hN
            mem_340277776_solutionsPStar hb hck (by decide) (by decide)⟩
        · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases hk_cases with rfl | rfl | rfl <;>
            { rw [hb, hck] at hdvd_D; exfalso; revert hdvd_D; decide }
      · rw [hb, hck] at hdvd_D
        exact False.elim (not_dvd_mul_ten_pow (q := 13) (by decide) (by decide) (by decide) hdvd_D)
      · by_cases hk2 : 2 ≤ k
        · right; right; right; right; right; left
          exact ⟨hk2, eq_extendNumberIter_of_ten_digits (by decide) hk2 hN
            mem_24996_solutionsPStar hb hck (by decide) (by decide)⟩
        · have : k = 1 := by omega
          subst this; rw [hb, hck] at hdvd_D; exfalso; revert hdvd_D; decide
    · have hb : b = 9 := by omega
      right; right; right; left
      exact eq_extendNumberIter_of_ten_digits le_rfl hk hN mem_498_solutionsPStar hb hck
        (by decide) (by decide)
  · rintro (rfl | rfl | rfl | rfl | ⟨hk2, rfl⟩ | ⟨hk2, rfl⟩ | ⟨hk3, rfl⟩ | ⟨hk4, rfl⟩)
    · simpa [show 1 + (k - 1) = k by omega] using
        extendNumberIter_mem_solutionsPStar (m := k - 1) le_rfl mem_164_solutionsPStar
    · simpa [show 1 + (k - 1) = k by omega] using
        extendNumberIter_mem_solutionsPStar (m := k - 1) le_rfl mem_265_solutionsPStar
    · simpa [show 1 + (k - 1) = k by omega] using
        extendNumberIter_mem_solutionsPStar (m := k - 1) le_rfl mem_195_solutionsPStar
    · simpa [show 1 + (k - 1) = k by omega] using
        extendNumberIter_mem_solutionsPStar (m := k - 1) le_rfl mem_498_solutionsPStar
    · simpa [show 2 + (k - 2) = k by omega] using
        extendNumberIter_mem_solutionsPStar (m := k - 2) (by decide) mem_21775_solutionsPStar
    · simpa [show 2 + (k - 2) = k by omega] using
        extendNumberIter_mem_solutionsPStar (m := k - 2) (by decide) mem_24996_solutionsPStar
    · simpa [show 3 + (k - 3) = k by omega] using
        extendNumberIter_mem_solutionsPStar (m := k - 3) (by decide) mem_1249992_solutionsPStar
    · simpa [show 4 + (k - 4) = k by omega] using
        extendNumberIter_mem_solutionsPStar (m := k - 4) (by decide) mem_340277776_solutionsPStar

/-- For every `4 ≤ k`, base `10` has exactly `8` solutions of `P*_k`. -/
theorem card_solutionsPStar_ten {k : ℕ} (hk : 4 ≤ k) :
    (solutionsPStar 10 k).card = 8 := by
  let g : Fin 8 → ℕ :=
    ![extendNumberIter 10 1 (k - 1) 164,
      extendNumberIter 10 1 (k - 1) 265,
      extendNumberIter 10 1 (k - 1) 195,
      extendNumberIter 10 1 (k - 1) 498,
      extendNumberIter 10 2 (k - 2) 21775,
      extendNumberIter 10 2 (k - 2) 24996,
      extendNumberIter 10 3 (k - 3) 1249992,
      extendNumberIter 10 4 (k - 4) 340277776]
  have hpairs : ∀ i : Fin 8,
      ((g i / 10 ^ k) % 10, (g i % 10 ^ k) % 10) =
        ![(6, 4), (6, 5), (9, 5), (9, 8), (7, 5), (9, 6), (9, 2), (7, 6)] i := by
    intro i
    fin_cases i
    · have h := mid_and_last_extendNumberIter (m := k - 1) le_rfl mem_164_solutionsPStar
      rw [show 1 + (k - 1) = k by omega] at h; dsimp [g]; rw [h.1, h.2]; decide
    · have h := mid_and_last_extendNumberIter (m := k - 1) le_rfl mem_265_solutionsPStar
      rw [show 1 + (k - 1) = k by omega] at h; dsimp [g]; rw [h.1, h.2]; decide
    · have h := mid_and_last_extendNumberIter (m := k - 1) le_rfl mem_195_solutionsPStar
      rw [show 1 + (k - 1) = k by omega] at h; dsimp [g]; rw [h.1, h.2]; decide
    · have h := mid_and_last_extendNumberIter (m := k - 1) le_rfl mem_498_solutionsPStar
      rw [show 1 + (k - 1) = k by omega] at h; dsimp [g]; rw [h.1, h.2]; decide
    · have h := mid_and_last_extendNumberIter (m := k - 2) (by decide) mem_21775_solutionsPStar
      rw [show 2 + (k - 2) = k by omega] at h; dsimp [g]; rw [h.1, h.2]; decide
    · have h := mid_and_last_extendNumberIter (m := k - 2) (by decide) mem_24996_solutionsPStar
      rw [show 2 + (k - 2) = k by omega] at h; dsimp [g]; rw [h.1, h.2]; decide
    · have h := mid_and_last_extendNumberIter (m := k - 3) (by decide) mem_1249992_solutionsPStar
      rw [show 3 + (k - 3) = k by omega] at h; dsimp [g]; rw [h.1, h.2]; decide
    · have h := mid_and_last_extendNumberIter (m := k - 4) (by decide) mem_340277776_solutionsPStar
      rw [show 4 + (k - 4) = k by omega] at h; dsimp [g]; rw [h.1, h.2]; decide
  have hinj : Function.Injective g := by
    intro i j hij
    have hpair_eq : ((g i / 10 ^ k) % 10, (g i % 10 ^ k) % 10) =
        ((g j / 10 ^ k) % 10, (g j % 10 ^ k) % 10) := by rw [hij]
    rw [hpairs i, hpairs j] at hpair_eq
    fin_cases i <;> fin_cases j <;> simp_all
  have hset : solutionsPStar 10 k = Finset.univ.image g := by
    ext N
    rw [mem_solutionsPStar_ten_iff (by omega), Finset.mem_image]
    constructor
    · rintro (rfl | rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩)
      · exact ⟨0, Finset.mem_univ _, rfl⟩
      · exact ⟨1, Finset.mem_univ _, rfl⟩
      · exact ⟨2, Finset.mem_univ _, rfl⟩
      · exact ⟨3, Finset.mem_univ _, rfl⟩
      · exact ⟨4, Finset.mem_univ _, rfl⟩
      · exact ⟨5, Finset.mem_univ _, rfl⟩
      · exact ⟨6, Finset.mem_univ _, rfl⟩
      · exact ⟨7, Finset.mem_univ _, rfl⟩
    · rintro ⟨i, _, rfl⟩
      fin_cases i <;> simp [g, show 2 ≤ k by omega, show 3 ≤ k by omega, hk]
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_fin]

end Papers.arxiv_2302_00479
