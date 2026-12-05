module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02427.RankSelectDS
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regimes 1 & 2 Space Bounds for Lemma 8 (`RankSelectDS`)

This module proves the uniform quantitative bit-space and word-space bounds for Regime 1
(`SmallRankSelect`, `A ^ 8 ≤ L`) and Regime 2 (`WaveletTree`, `L < A ^ 8 ∧ A ≤ L ^ 4`) of
Lemma 8 (`lem:rankselect`, `main.tex:343-345`, Golynski–Munro–Rao 2006), together with the
elementary arithmetic growth lemmas reused by `RankSelectSpace` for Regime 3 and the unified
`o(n log₂ A)` theorem.

## Main results

* `Papers.arxiv_2311_02427.r1_bits_ge_nlogA`: lower bound
  `N log₂ A ≤ (buildR1Data A S).bits.length`.
* `Papers.arxiv_2311_02427.r1_bits_le_uniform`: uniform Regime 1 upper bound
  `(buildR1Data A S).bits.length ≤ N log₂ A + 200 N / L₂`.
* `Papers.arxiv_2311_02427.r2_words_uniform`: uniform Regime 2 two-sided word-space bound.
-/

public section

namespace Papers.arxiv_2311_02427

/-! ### Elementary `Nat` and `Real.logb` Growth Helpers -/

lemma nat_pow8_le_two_pow {k : ℕ} (hk : 64 ≤ k) : k ^ 8 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : 64 * (m + 1) ≤ 65 * m := by omega
    have hp := Nat.pow_le_pow_left hstep 8
    rw [mul_pow, mul_pow] at hp
    have hc : 65 ^ 8 ≤ 2 * 64 ^ 8 := by norm_num
    have hmul : 64 ^ 8 * (m + 1) ^ 8 ≤ 64 ^ 8 * (2 * m ^ 8) := by
      calc 64 ^ 8 * (m + 1) ^ 8 ≤ 65 ^ 8 * m ^ 8 := hp
        _ ≤ (2 * 64 ^ 8) * m ^ 8 := Nat.mul_le_mul_right _ hc
        _ = 64 ^ 8 * (2 * m ^ 8) := by ring
    have hle : (m + 1) ^ 8 ≤ 2 * m ^ 8 := Nat.le_of_mul_le_mul_left hmul (by positivity)
    calc (m + 1) ^ 8 ≤ 2 * m ^ 8 := hle
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ]; ring

lemma nat_cube_le_four_two_pow (k : ℕ) : k ^ 3 ≤ 4 * 2 ^ k := by
  match k with
  | 0 => norm_num
  | 1 => norm_num
  | 2 => norm_num
  | 3 => norm_num
  | 4 => norm_num
  | k + 5 =>
    have hbase : ∀ m, 5 ≤ m → m ^ 3 ≤ 4 * 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have hstep : 5 * (n + 1) ≤ 6 * n := by omega
        have hp := Nat.pow_le_pow_left hstep 3
        rw [mul_pow, mul_pow] at hp
        have hc : 6 ^ 3 ≤ 2 * 5 ^ 3 := by norm_num
        have hmul : 5 ^ 3 * (n + 1) ^ 3 ≤ 5 ^ 3 * (2 * n ^ 3) := by
          calc 5 ^ 3 * (n + 1) ^ 3 ≤ 6 ^ 3 * n ^ 3 := hp
            _ ≤ (2 * 5 ^ 3) * n ^ 3 := Nat.mul_le_mul_right _ hc
            _ = 5 ^ 3 * (2 * n ^ 3) := by ring
        have hle : (n + 1) ^ 3 ≤ 2 * n ^ 3 := Nat.le_of_mul_le_mul_left hmul (by positivity)
        calc (n + 1) ^ 3 ≤ 2 * n ^ 3 := hle
          _ ≤ 2 * (4 * 2 ^ n) := Nat.mul_le_mul_left 2 ih
          _ = 4 * 2 ^ (n + 1) := by rw [pow_succ]; ring
    exact hbase (k + 5) (by omega)

lemma nat_add2_sq_le_20_two_pow_half {L : ℕ} (hL : 8 ≤ L) :
    (L + 2) ^ 2 ≤ 20 * 2 ^ (L / 2) := by
  have hk : 4 ≤ L / 2 := by omega
  have h1 : L + 2 ≤ 2 * (L / 2) + 3 := by omega
  have hgen : ∀ k, 4 ≤ k → (2 * k + 3) ^ 2 ≤ 20 * 2 ^ k := by
    intro k hk4
    induction k, hk4 using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [pow_succ 2 m]; nlinarith
  exact (Nat.pow_le_pow_left h1 2).trans (hgen (L / 2) hk)

lemma nat_log2_le_real_logb {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle

lemma real_logb_lt_nat_log2_succ {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) < (Nat.log 2 n : ℝ) + 1 := by
  have hlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
  have hle := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hlt
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Nat.cast_add, Nat.cast_one] at hle
  exact hle

lemma rs_wordCount_mul_le {w m : ℕ} (hw : 1 ≤ w) : w * wordCount w m ≤ m + w := by
  rw [wordCount_eq]
  have hdiv := Nat.div_mul_le_self (m + w - 1) w
  rw [Nat.mul_comm] at hdiv; omega

lemma rs_m_le_wordCount_mul {w m : ℕ} (hw : 1 ≤ w) : m ≤ w * wordCount w m := by
  rw [wordCount_eq]
  have h1 := Nat.div_add_mod (m + w - 1) w
  have h2 := Nat.mod_lt (m + w - 1) (by omega : 0 < w)
  omega

lemma list_sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx ↦ h x (by simp [hx]))

lemma list_sum_map_add {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x ↦ f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; omega

lemma list_sum_map_mul_left {α : Type*} (l : List α) (c : ℕ) (f : α → ℕ) :
    (l.map fun x ↦ c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma list_sum_map_mul_right {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun x ↦ f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma list_sum_div_le {α : Type*} (l : List α) (f : α → ℕ) (d : ℕ) :
    (l.map fun x ↦ f x / d).sum ≤ (l.map f).sum / d := by
  by_cases hd : d = 0
  · subst hd; simp
  · apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [← list_sum_map_mul_right]
    exact list_sum_map_le l _ _ fun x _ ↦ Nat.div_mul_le_self (f x) d

lemma real_mul_logb_div_le {m A : ℕ} (hm : 1 ≤ m) (hA : m ≤ A) :
    (m : ℝ) * Real.logb 2 ((A : ℝ) / (m : ℝ)) ≤ 2 * (A : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  have hAR : (0 : ℝ) < (A : ℝ) := by
    have : 1 ≤ A := le_trans hm hA; positivity
  have hlog : Real.log ((A : ℝ) / (m : ℝ)) ≤ (A : ℝ) / (m : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hAR hmR)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h1; linarith
  have hlog_nn : 0 ≤ Real.log ((A : ℝ) / (m : ℝ)) := by
    apply Real.log_nonneg; rw [one_le_div hmR]; exact_mod_cast hA
  have hdiv : Real.logb 2 ((A : ℝ) / (m : ℝ)) ≤ 2 * Real.log ((A : ℝ) / (m : ℝ)) := by
    rw [Real.logb, div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
    nlinarith
  have hmul : (m : ℝ) * Real.log ((A : ℝ) / (m : ℝ)) ≤ (A : ℝ) := by
    calc (m : ℝ) * Real.log ((A : ℝ) / (m : ℝ))
        ≤ (m : ℝ) * ((A : ℝ) / (m : ℝ) - 1) := mul_le_mul_of_nonneg_left hlog hmR.le
      _ = (A : ℝ) - (m : ℝ) := by field_simp
      _ ≤ (A : ℝ) := by linarith
  nlinarith

/-! ### Regime 1 Uniform Bit-Length Bounds -/

/-- Lower bound: Regime 1 raw packed blocks always occupy at least `N log₂ A` bits. -/
theorem r1_bits_ge_nlogA {A : ℕ} {S : List ℕ} (hA : 2 ≤ A) :
    (S.length : ℝ) * Real.logb 2 (A : ℝ) ≤ ((buildR1Data A S).bits.length : ℝ) := by
  set N := S.length; set b := r1BlockSize A N; set wBlk := r1BlockWidth A N
  have hb_pos : 1 ≤ b := (r1Params_pos A N).2.2.1
  have hraw_len : (buildR1Data A S).rawBlocks.length = N / b + 2 := by
    rw [(buildR1Data_spec A S).2.2.1]; simp [r1NumBlocks_eq, N, b]
  have hbits_ge : (N / b + 2) * wBlk ≤ (buildR1Data A S).bits.length := by
    rw [← hraw_len, (buildR1Data_spec A S).2.2.2.2.2.2.2.2.2.2.2.2.2]
    simp only [List.length_append, length_encodeArray]
    change (buildR1Data A S).rawBlocks.length * r1BlockWidth A S.length ≤ _; omega
  have hAb_pos : 1 ≤ A ^ b := Nat.one_le_pow b A (by omega)
  have hpow_ge : (A : ℝ) ^ b ≤ (2 : ℝ) ^ wBlk := by
    have hnat : A ^ b ≤ 2 ^ wBlk := by
      have hlt : A ^ b - 1 < 2 ^ bitWidth (A ^ b - 1) := lt_two_pow_bitWidth le_rfl
      change A ^ b - 1 < 2 ^ wBlk at hlt; omega
    exact_mod_cast hnat
  have hwBlk_ge : (b : ℝ) * Real.logb 2 (A : ℝ) ≤ (wBlk : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow_ge
    rwa [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
  have hN_le : (N : ℝ) ≤ ((N / b + 2 : ℕ) : ℝ) * (b : ℝ) := by
    have hnat : N ≤ (N / b + 2) * b := by
      have h1 := Nat.div_add_mod N b
      have h2 := Nat.mod_lt N (by omega : 0 < b)
      have h3 : (N / b + 2) * b = b * (N / b) + 2 * b := by ring
      omega
    exact_mod_cast hnat
  have hlog_nn : 0 ≤ Real.logb 2 (A : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ A))
  calc (N : ℝ) * Real.logb 2 (A : ℝ)
      ≤ (((N / b + 2 : ℕ) : ℝ) * (b : ℝ)) * Real.logb 2 (A : ℝ) :=
        mul_le_mul_of_nonneg_right hN_le hlog_nn
    _ = ((N / b + 2 : ℕ) : ℝ) * ((b : ℝ) * Real.logb 2 (A : ℝ)) := by ring
    _ ≤ ((N / b + 2 : ℕ) : ℝ) * (wBlk : ℝ) := mul_le_mul_of_nonneg_left hwBlk_ge (by positivity)
    _ ≤ ((buildR1Data A S).bits.length : ℝ) := by exact_mod_cast hbits_ge

/-- Uniform Regime 1 upper bound: for `Nat.log 2 N ≥ 2 ^ 64` and `2 ≤ A`, `A ^ 8 ≤ L`,
`(buildR1Data A S).bits.length ≤ N log₂ A + 200 * N / L₂`. -/
theorem r1_bits_le_uniform {A : ℕ} {S : List ℕ} (hA : 2 ≤ A) (hS : ∀ v ∈ S, v < A)
    (hL64 : 2 ^ 64 ≤ Nat.log 2 S.length) (hA8 : A ^ 8 ≤ Nat.log 2 S.length) :
    let N := S.length
    let L2 := Nat.log 2 (Nat.log 2 N)
    ((buildR1Data A S).bits.length : ℝ) ≤
      (N : ℝ) * Real.logb 2 (A : ℝ) + 200 * (N : ℝ) / (L2 : ℝ) := by
  dsimp only
  set N := S.length; set L := Nat.log 2 N; set L2 := Nat.log 2 L
  have hL_ge : 2 ^ 64 ≤ L := hL64
  have hL2_ge : 64 ≤ L2 := by
    have h1 := Nat.log_mono_right (b := 2) hL64
    have h2 : Nat.log 2 (2 ^ 64) = 64 := Nat.log_pow (by omega) 64
    omega
  have hr1L : r1L N = L := max_eq_right (by omega)
  have hr1L2 : r1L2 N = L2 := by
    rw [r1L2_eq, hr1L]; change max 1 L2 = L2; exact max_eq_right (by omega)
  have hL2_8 : L2 ^ 8 ≤ L := (nat_pow8_le_two_pow hL2_ge).trans (Nat.pow_log_le_self 2 (by omega))
  have hN0 : N ≠ 0 := by
    intro h0; dsimp only [L] at hL64; rw [h0, Nat.log_zero_right] at hL64
    exact absurd hL64 (by norm_num)
  have h2L_le_N : 2 ^ L ≤ N := Nat.pow_log_le_self 2 hN0
  have hL_lt_2L2 : L < 2 ^ (L2 + 1) := Nat.lt_pow_succ_log_self (by omega) L
  have hL2_le_L : L2 ≤ L := Nat.log_le_self 2 L
  have hwA_le : bitWidth A ≤ L2 := by
    rw [bitWidth_eq]
    have h1 : 2 ^ (8 * Nat.log 2 A) ≤ L := by
      rw [mul_comm, pow_mul]
      exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 8).trans hA8
    have hlt : 2 ^ (8 * Nat.log 2 A) < 2 ^ (L2 + 1) := lt_of_le_of_lt h1 hL_lt_2L2
    have hle : 8 * Nat.log 2 A < L2 + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
    omega
  have hAL2_5 : A * L2 ^ 5 ≤ L := by
    by_contra hnot
    have hlt : L < A * L2 ^ 5 := Nat.lt_of_not_ge hnot
    have hp := Nat.pow_lt_pow_left hlt (by omega : 8 ≠ 0)
    rw [mul_pow, ← pow_mul, show 5 * 8 = 40 by norm_num] at hp
    have h1 : A ^ 8 * L2 ^ 40 ≤ L ^ 6 := by
      have h5 := Nat.pow_le_pow_left hL2_8 5
      rw [← pow_mul, show 8 * 5 = 40 by norm_num] at h5
      have hmul := Nat.mul_le_mul hA8 h5
      have : L * L ^ 5 = L ^ 6 := by ring
      omega
    have h2 : L ^ 6 ≤ L ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hA_le_L : A ≤ L := le_trans (Nat.le_mul_of_pos_right A (by positivity)) hAL2_5
  set b := r1BlockSize A N
  have hb1 : 1 ≤ b := (r1Params_pos A N).2.2.1
  have hb_eq : b = L / (4 * bitWidth A) := by
    dsimp only [b]; rw [r1BlockSize_eq, hr1L]
    apply max_eq_right
    have : 4 * bitWidth A ≤ 4 * L2 := by omega
    have h4L2 : 4 * L2 ≤ L := by
      have : L2 ^ 2 ≤ L := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 8)) hL2_8
      nlinarith
    exact (Nat.le_div_iff_mul_le (by have := one_le_bitWidth A; omega)).mpr (by omega)
  have hb_le_L : b ≤ L := by rw [hb_eq]; exact Nat.div_le_self L _
  have h8bL2 : L ≤ 8 * b * L2 := by
    have hdiv := Nat.div_add_mod L (4 * bitWidth A)
    have hmod := Nat.mod_lt L (by have := one_le_bitWidth A; omega : 0 < 4 * bitWidth A)
    have h1 : 4 * bitWidth A * b ≤ 4 * L2 * b := Nat.mul_le_mul_right b (by omega)
    rw [← hb_eq] at hdiv
    have h2 : L ≤ 4 * b * L2 + 4 * L2 := by
      have : 4 * L2 * b = 4 * b * L2 := by ring
      omega
    have h3 : 4 * L2 ≤ 4 * b * L2 := by
      calc 4 * L2 = 4 * 1 * L2 := by ring
        _ ≤ 4 * b * L2 := Nat.mul_le_mul_right L2 (Nat.mul_le_mul_left 4 hb1)
    have h4 : 4 * b * L2 + 4 * b * L2 = 8 * b * L2 := by ring
    clear * - h2 h3 h4; omega
  have hNbL : N / b * L ≤ 8 * N * L2 := by
    have h1 : N / b * b ≤ N := Nat.div_mul_le_self N b
    calc N / b * L ≤ N / b * (8 * b * L2) := Nat.mul_le_mul_left _ h8bL2
      _ = 8 * (N / b * b) * L2 := by ring
      _ ≤ 8 * N * L2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 h1)
  have hL6_le_2half : L ^ 6 ≤ 2 ^ (L / 2) := by
    have hL2_6 : L ^ 6 < 2 ^ (6 * (L2 + 1)) := by
      have := Nat.pow_lt_pow_left hL_lt_2L2 (by omega : 6 ≠ 0)
      rw [← pow_mul, Nat.mul_comm] at this; exact this
    have hexp1 : 12 * (L2 + 1) + 2 ≤ L := by
      have : L2 ^ 2 ≤ L := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 8)) hL2_8
      nlinarith
    have hexp : 6 * (L2 + 1) ≤ L / 2 := by omega
    exact (le_of_lt hL2_6).trans (Nat.pow_le_pow_right (by omega) hexp)
  have hL4_N : L ^ 4 * L2 ≤ N := by
    have h1 : L ^ 4 * L2 ≤ L ^ 6 := by
      have : L2 ≤ L ^ 2 := le_trans hL2_le_L (by nlinarith)
      calc L ^ 4 * L2 ≤ L ^ 4 * L ^ 2 := Nat.mul_le_mul_left _ this
        _ = L ^ 6 := by ring
    exact h1.trans (hL6_le_2half.trans
      ((Nat.pow_le_pow_right (by omega) (by omega)).trans h2L_le_N))
  have hAb_le : A ^ b ≤ 2 ^ (L / 4) := by
    have hA_pow : A ≤ 2 ^ bitWidth A := le_of_lt (lt_two_pow_bitWidth le_rfl)
    have h1 : A ^ b ≤ 2 ^ (bitWidth A * b) := by
      calc A ^ b ≤ (2 ^ bitWidth A) ^ b := Nat.pow_le_pow_left hA_pow b
        _ = 2 ^ (bitWidth A * b) := (pow_mul 2 _ b).symm
    have hexp : bitWidth A * b ≤ L / 4 := by
      rw [hb_eq]
      have hdiv := Nat.div_mul_le_self L (4 * bitWidth A)
      have : L / (4 * bitWidth A) * (4 * bitWidth A) =
          4 * (bitWidth A * (L / (4 * bitWidth A))) := by ring
      omega
    exact h1.trans (Nat.pow_le_pow_right (by omega) hexp)
  have hR_div : ∀ (X c : ℕ), X * L2 ≤ c * N → (X : ℝ) ≤ (c : ℝ) * (N : ℝ) / (L2 : ℝ) := by
    intro X c hX
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (L2 : ℝ))]
    exact_mod_cast hX
  have h1_fr : (A ^ b * b * bitWidth A + A ^ b * A * (2 * b + 1) * bitWidth b) * L2 ≤ 4 * N := by
    have hwb : bitWidth b ≤ L := by
      rw [bitWidth_eq]
      have h1 : Nat.log 2 b ≤ L2 := Nat.log_mono_right hb_le_L
      have h2 : L2 ^ 2 ≤ L := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 8)) hL2_8
      nlinarith
    have h2 : A ^ b * b * bitWidth A + A ^ b * A * (2 * b + 1) * bitWidth b ≤
        A ^ b * (4 * L ^ 3) := by
      have h1a : b * bitWidth A ≤ L ^ 3 := by
        calc b * bitWidth A ≤ L * L := Nat.mul_le_mul hb_le_L (le_trans hwA_le hL2_le_L)
          _ ≤ L * L * L := Nat.le_mul_of_pos_right _ (by omega)
          _ = L ^ 3 := by ring
      have h1b : A * (2 * b + 1) * bitWidth b ≤ 3 * L ^ 3 := by
        have h2b : 2 * b + 1 ≤ 3 * L := by omega
        calc A * (2 * b + 1) * bitWidth b ≤ L * (3 * L) * L :=
              Nat.mul_le_mul (Nat.mul_le_mul hA_le_L h2b) hwb
          _ = 3 * L ^ 3 := by ring
      calc A ^ b * b * bitWidth A + A ^ b * A * (2 * b + 1) * bitWidth b
          = A ^ b * (b * bitWidth A + A * (2 * b + 1) * bitWidth b) := by ring
        _ ≤ A ^ b * (4 * L ^ 3) := Nat.mul_le_mul_left _ (by omega)
    calc (A ^ b * b * bitWidth A + A ^ b * A * (2 * b + 1) * bitWidth b) * L2
        ≤ A ^ b * (4 * L ^ 3) * L2 := Nat.mul_le_mul_right _ h2
      _ = 4 * (A ^ b * (L ^ 3 * L2)) := by ring
      _ ≤ 4 * (2 ^ (L / 4) * L ^ 6) := by
          apply Nat.mul_le_mul_left 4 (Nat.mul_le_mul hAb_le _)
          calc L ^ 3 * L2 ≤ L ^ 3 * L := Nat.mul_le_mul_left _ hL2_le_L
            _ = L ^ 4 := by ring
            _ ≤ L ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ 4 * (2 ^ (L / 4) * 2 ^ (L / 2)) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hL6_le_2half)
      _ = 4 * 2 ^ (L / 4 + L / 2) := by rw [← pow_add]
      _ ≤ 4 * 2 ^ L := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ 4 * N := Nat.mul_le_mul_left 4 h2L_le_N
  have hwN_le : bitWidth N ≤ 2 * L := by rw [bitWidth_eq]; omega
  have hwPtr_le : r1PtrWidth A N ≤ 2 * L := by
    rw [r1PtrWidth_eq, bitWidth_eq, hr1L]
    have hlt : N + A * L + 2 < 2 ^ (2 * L - 1) := by
      have hN_lt : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) N
      have hAL : A * L + 2 ≤ L ^ 3 := by
        have : A * L ≤ L * L := Nat.mul_le_mul_right L hA_le_L; nlinarith
      have h3 : L ^ 3 ≤ 2 ^ (L + 1) :=
        (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 6)).trans
          (hL6_le_2half.trans (Nat.pow_le_pow_right (by omega) (by omega)))
      have hpow : 2 ^ (L + 2) ≤ 2 ^ (2 * L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2p : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [pow_succ]; ring
      omega
    have hlog : Nat.log 2 (N + A * L + 2) < 2 * L - 1 := Nat.log_lt_of_lt_pow (by omega) hlt
    omega
  have h2_sr : A * (N / r1RankSuperSize A N + 1) * bitWidth N * L2 ≤ 4 * N := by
    have hs1_ge : L ^ 2 ≤ r1RankSuperSize A N := by
      rw [r1RankSuperSize_eq, r1RankSuperK_eq, hr1L]
      exact Nat.le_mul_of_pos_right (L ^ 2) hb1
    have hdiv : N / r1RankSuperSize A N ≤ N / L ^ 2 := Nat.div_le_div_left hs1_ge (by positivity)
    have h1 : (N / L ^ 2) * L ^ 2 ≤ N := Nat.div_mul_le_self N (L ^ 2)
    have hAL2 : A * L2 ≤ L :=
      (Nat.mul_le_mul_left A (Nat.le_self_pow (by omega : 5 ≠ 0) L2)).trans hAL2_5
    have hpart1 : A * (N / r1RankSuperSize A N) * bitWidth N * L2 ≤ 2 * N := by
      calc A * (N / r1RankSuperSize A N) * bitWidth N * L2
          ≤ A * (N / L ^ 2) * (2 * L) * L2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left A hdiv) hwN_le)
        _ = 2 * ((A * L2) * L) * (N / L ^ 2) := by ring
        _ ≤ 2 * (L * L) * (N / L ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right L hAL2))
        _ = 2 * ((N / L ^ 2) * L ^ 2) := by ring
        _ ≤ 2 * N := Nat.mul_le_mul_left 2 h1
    have hpart2 : A * 1 * bitWidth N * L2 ≤ 2 * N := by
      calc A * 1 * bitWidth N * L2 ≤ L * 1 * (2 * L) * L2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hwN_le)
        _ = 2 * (L ^ 2 * L2) := by ring
        _ ≤ 2 * (L ^ 4 * L2) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right (by omega) (by omega)))
        _ ≤ 2 * N := Nat.mul_le_mul_left 2 hL4_N
    have hexp : A * (N / r1RankSuperSize A N + 1) * bitWidth N * L2 =
        A * (N / r1RankSuperSize A N) * bitWidth N * L2 + A * 1 * bitWidth N * L2 := by ring
    clear * - hpart1 hpart2 hexp; omega
  have h3_br : A * (N / b + 1) * bitWidth (r1RankSuperSize A N) * L2 ≤ 40 * N := by
    have hws1 : bitWidth (r1RankSuperSize A N) ≤ 4 * L2 := by
      have heq : r1RankSuperSize A N = L ^ 2 * b := by
        rw [r1RankSuperSize_eq, r1RankSuperK_eq, hr1L]
      rw [heq, bitWidth_eq]
      have hlt : L ^ 2 * b < 2 ^ (3 * (L2 + 1)) := by
        calc L ^ 2 * b ≤ L ^ 2 * L := Nat.mul_le_mul_left _ hb_le_L
          _ = L ^ 3 := by ring
          _ < (2 ^ (L2 + 1)) ^ 3 := Nat.pow_lt_pow_left hL_lt_2L2 (by omega)
          _ = 2 ^ (3 * (L2 + 1)) := by rw [← pow_mul, Nat.mul_comm]
      have hlog : Nat.log 2 (L ^ 2 * b) < 3 * (L2 + 1) := by
        apply Nat.log_lt_of_lt_pow (by positivity) hlt
      clear * - hlog hL2_ge; omega
    have hAL2_3 : A * L2 ^ 3 ≤ L :=
      (Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 5))).trans hAL2_5
    have hpart1 : A * (N / b) * bitWidth (r1RankSuperSize A N) * L2 ≤ 32 * N := by
      apply Nat.le_of_mul_le_mul_right (c := L) _ (by clear * - hL_ge; omega)
      calc A * (N / b) * bitWidth (r1RankSuperSize A N) * L2 * L
          ≤ A * (N / b) * (4 * L2) * L2 * L :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hws1))
        _ = 4 * (A * L2 ^ 2) * (N / b * L) := by ring
        _ ≤ 4 * (A * L2 ^ 2) * (8 * N * L2) := Nat.mul_le_mul_left _ hNbL
        _ = 32 * N * (A * L2 ^ 3) := by ring
        _ ≤ 32 * N * L := Nat.mul_le_mul_left _ hAL2_3
    have hpart2 : A * 1 * bitWidth (r1RankSuperSize A N) * L2 ≤ 4 * N := by
      calc A * 1 * bitWidth (r1RankSuperSize A N) * L2
          ≤ L * 1 * (4 * L2) * L2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hws1)
        _ = 4 * (L * L2 ^ 2) := by ring
        _ ≤ 4 * (L ^ 4 * L2) := by
            apply Nat.mul_le_mul_left 4
            calc L * L2 ^ 2 = (L * L2) * L2 := by ring
              _ ≤ (L * L ^ 3) * L2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left L
                  (le_trans hL2_le_L (Nat.le_self_pow (by omega : 3 ≠ 0) L)))
              _ = L ^ 4 * L2 := by ring
        _ ≤ 4 * N := Nat.mul_le_mul_left 4 hL4_N
    have hexp : A * (N / b + 1) * bitWidth (r1RankSuperSize A N) * L2 =
        A * (N / b) * bitWidth (r1RankSuperSize A N) * L2 +
        A * 1 * bitWidth (r1RankSuperSize A N) * L2 := by ring
    clear * - hpart1 hpart2 hexp; omega
  have h4_cb_sd : (A * r1PtrWidth A N + 4 * (N / r1SelS1 N + A) * r1PtrWidth A N) * L2 ≤
      20 * N := by
    have hS1_eq : r1SelS1 N = L * L2 ^ 2 := by rw [r1SelS1_eq, r1SelS2_eq, hr1L, hr1L2]
    have h1 : (N / r1SelS1 N) * (L * L2 ^ 2) ≤ N := by
      rw [← hS1_eq]; exact Nat.div_mul_le_self _ _
    have hp1 : 4 * (N / r1SelS1 N) * r1PtrWidth A N * L2 ≤ 8 * N := by
      calc 4 * (N / r1SelS1 N) * r1PtrWidth A N * L2
          ≤ 4 * (N / r1SelS1 N) * (2 * L) * L2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hwPtr_le)
        _ ≤ 4 * (N / r1SelS1 N) * (2 * L) * L2 ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : 2 ≠ 0) L2)
        _ = 8 * ((N / r1SelS1 N) * (L * L2 ^ 2)) := by ring
        _ ≤ 8 * N := Nat.mul_le_mul_left 8 h1
    have hp2 : 5 * A * r1PtrWidth A N * L2 ≤ 10 * N := by
      calc 5 * A * r1PtrWidth A N * L2
          ≤ 5 * L * (2 * L) * L2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hwPtr_le)
        _ = 10 * (L ^ 2 * L2) := by ring
        _ ≤ 10 * (L ^ 4 * L2) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right (by omega) (by omega)))
        _ ≤ 10 * N := Nat.mul_le_mul_left 10 hL4_N
    have hexp : (A * r1PtrWidth A N + 4 * (N / r1SelS1 N + A) * r1PtrWidth A N) * L2 =
        4 * (N / r1SelS1 N) * r1PtrWidth A N * L2 + 5 * A * r1PtrWidth A N * L2 := by ring
    clear * - hp1 hp2 hexp; omega
  have h5_ls : A * (N / r1SelT1 N) * r1SelS1 N * bitWidth N * L2 ≤ 2 * N := by
    have hT1_eq : r1SelT1 N = L ^ 2 * r1SelS1 N := by rw [r1SelT1_eq, hr1L]
    have h1 : (N / r1SelT1 N) * (L ^ 2 * r1SelS1 N) ≤ N := by
      rw [← hT1_eq]; exact Nat.div_mul_le_self _ _
    have hAL2 : A * L2 ≤ L :=
      (Nat.mul_le_mul_left A (Nat.le_self_pow (by omega : 5 ≠ 0) L2)).trans hAL2_5
    calc A * (N / r1SelT1 N) * r1SelS1 N * bitWidth N * L2
        ≤ A * (N / r1SelT1 N) * r1SelS1 N * (2 * L) * L2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hwN_le)
      _ = 2 * ((A * L2) * L) * ((N / r1SelT1 N) * r1SelS1 N) := by ring
      _ ≤ 2 * (L * L) * ((N / r1SelT1 N) * r1SelS1 N) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right L hAL2))
      _ = 2 * ((N / r1SelT1 N) * (L ^ 2 * r1SelS1 N)) := by ring
      _ ≤ 2 * N := Nat.mul_le_mul_left 2 h1
  have hwT1_le : bitWidth (r1SelT1 N) ≤ 6 * L2 := by
    have heq : r1SelT1 N = L ^ 2 * (L * L2 ^ 2) := by
      rw [r1SelT1_eq, r1SelS1_eq, r1SelS2_eq, hr1L, hr1L2]
    rw [heq, bitWidth_eq]
    have hlt : L ^ 2 * (L * L2 ^ 2) < 2 ^ (5 * (L2 + 1)) := by
      calc L ^ 2 * (L * L2 ^ 2) ≤ L ^ 2 * (L * L ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL2_le_L 2))
        _ = L ^ 5 := by ring
        _ < (2 ^ (L2 + 1)) ^ 5 := Nat.pow_lt_pow_left hL_lt_2L2 (by omega)
        _ = 2 ^ (5 * (L2 + 1)) := by rw [← pow_mul, Nat.mul_comm]
    have hlog : Nat.log 2 (L ^ 2 * (L * L2 ^ 2)) < 5 * (L2 + 1) :=
      Nat.log_lt_of_lt_pow (by positivity) hlt
    clear * - hlog hL2_ge; omega
  have h6_md : 3 * (N / r1SelS1 N + A) * L * bitWidth (r1SelT1 N) * L2 ≤ 36 * N := by
    have hS1_eq : r1SelS1 N = L * L2 ^ 2 := by rw [r1SelS1_eq, r1SelS2_eq, hr1L, hr1L2]
    have h1 : (N / r1SelS1 N) * (L * L2 ^ 2) ≤ N := by
      rw [← hS1_eq]; exact Nat.div_mul_le_self _ _
    have hp1 : 3 * (N / r1SelS1 N) * L * bitWidth (r1SelT1 N) * L2 ≤ 18 * N := by
      calc 3 * (N / r1SelS1 N) * L * bitWidth (r1SelT1 N) * L2
          ≤ 3 * (N / r1SelS1 N) * L * (6 * L2) * L2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hwT1_le)
        _ = 18 * ((N / r1SelS1 N) * (L * L2 ^ 2)) := by ring
        _ ≤ 18 * N := Nat.mul_le_mul_left 18 h1
    have hp2 : 3 * A * L * bitWidth (r1SelT1 N) * L2 ≤ 18 * N := by
      calc 3 * A * L * bitWidth (r1SelT1 N) * L2
          ≤ 3 * L * L * (6 * L2) * L2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right L (by omega)) hwT1_le)
        _ = 18 * (L ^ 2 * L2 ^ 2) := by ring
        _ ≤ 18 * (L ^ 4 * L2) := by
            apply Nat.mul_le_mul_left 18
            calc L ^ 2 * L2 ^ 2 = (L ^ 2 * L2) * L2 := by ring
              _ ≤ (L ^ 2 * L ^ 2) * L2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
                  (le_trans hL2_le_L (Nat.le_self_pow (by omega : 2 ≠ 0) L)))
              _ = L ^ 4 * L2 := by ring
        _ ≤ 18 * N := Nat.mul_le_mul_left 18 hL4_N
    have hexp : 3 * (N / r1SelS1 N + A) * L * bitWidth (r1SelT1 N) * L2 =
        3 * (N / r1SelS1 N) * L * bitWidth (r1SelT1 N) * L2 +
        3 * A * L * bitWidth (r1SelT1 N) * L2 := by ring
    clear * - hp1 hp2 hexp; omega
  have h7_lm : A * (N / b) * r1SelS2 N * bitWidth (r1SelT1 N) * L2 ≤ 48 * N := by
    have hS2_eq : r1SelS2 N = L2 ^ 2 := by rw [r1SelS2_eq, hr1L2]
    rw [hS2_eq]
    apply Nat.le_of_mul_le_mul_right (c := L) _ (by clear * - hL_ge; omega)
    calc A * (N / b) * L2 ^ 2 * bitWidth (r1SelT1 N) * L2 * L
        ≤ A * (N / b) * L2 ^ 2 * (6 * L2) * L2 * L :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hwT1_le))
      _ = 6 * (A * L2 ^ 4) * (N / b * L) := by ring
      _ ≤ 6 * (A * L2 ^ 4) * (8 * N * L2) := Nat.mul_le_mul_left _ hNbL
      _ = 48 * N * (A * L2 ^ 5) := by ring
      _ ≤ 48 * N * L := Nat.mul_le_mul_left _ hAL2_5
  have h0_raw : (((N / b + 2) * r1BlockWidth A N : ℕ) : ℝ) ≤
      (N : ℝ) * Real.logb 2 (A : ℝ) + 12 * (N : ℝ) / (L2 : ℝ) := by
    have hwB := r1BlockWidth_le_real (N := N) hA
    have hNb_real : ((N / b : ℕ) : ℝ) * (b : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self N b
    have hNb_small : (N / b + 2 * L + 2) * L2 ≤ 12 * N := by
      have h1 : N / b * L2 ≤ 8 * N := by
        apply Nat.le_of_mul_le_mul_right (c := L) _ (by clear * - hL_ge; omega)
        calc N / b * L2 * L = L2 * (N / b * L) := by ring
          _ ≤ L2 * (8 * N * L2) := Nat.mul_le_mul_left _ hNbL
          _ = 8 * N * L2 ^ 2 := by ring
          _ ≤ 8 * N * L := Nat.mul_le_mul_left _
              (le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 8)) hL2_8)
      have h2 : (2 * L + 2) * L2 ≤ 4 * N := by
        have : 2 * L + 2 ≤ 4 * L ^ 4 := by
          have : L ≤ L ^ 4 := Nat.le_self_pow (by omega : 4 ≠ 0) L; clear * - this hL_ge; omega
        calc (2 * L + 2) * L2 ≤ 4 * L ^ 4 * L2 := Nat.mul_le_mul_right _ this
          _ = 4 * (L ^ 4 * L2) := by ring
          _ ≤ 4 * N := Nat.mul_le_mul_left 4 hL4_N
      have hexp : (N / b + 2 * L + 2) * L2 = N / b * L2 + (2 * L + 2) * L2 := by ring
      clear * - h1 h2 hexp; omega
    have hlogA_le : Real.logb 2 (A : ℝ) ≤ (bitWidth A : ℝ) := by
      have h1 := real_logb_lt_nat_log2_succ (by omega : 1 ≤ A)
      rw [bitWidth_eq]; push_cast; linarith
    have hbA_le_L : (b : ℝ) * Real.logb 2 (A : ℝ) ≤ (L : ℝ) := by
      have hnat : b * bitWidth A ≤ L := by
        rw [hb_eq]
        have h1 := Nat.div_mul_le_self L (4 * bitWidth A)
        have h2 : L / (4 * bitWidth A) * (4 * bitWidth A) =
            4 * (L / (4 * bitWidth A) * bitWidth A) := by ring
        clear * - h1 h2; omega
      have hR : (b : ℝ) * (bitWidth A : ℝ) ≤ (L : ℝ) := by exact_mod_cast hnat
      nlinarith [show (0 : ℝ) ≤ (b : ℝ) by positivity]
    have hdivR := hR_div (N / b + 2 * L + 2) 12 hNb_small
    push_cast at hdivR ⊢
    have hlog_nn : 0 ≤ Real.logb 2 (A : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ A))
    have hmul := mul_le_mul_of_nonneg_left hwB (by positivity : (0 : ℝ) ≤ ((N / b : ℕ) : ℝ) + 2)
    have hN_mul : ((N / b : ℕ) : ℝ) * ((b : ℝ) * Real.logb 2 (A : ℝ)) ≤
        (N : ℝ) * Real.logb 2 (A : ℝ) := by
      calc ((N / b : ℕ) : ℝ) * ((b : ℝ) * Real.logb 2 (A : ℝ))
          = (((N / b : ℕ) : ℝ) * (b : ℝ)) * Real.logb 2 (A : ℝ) := by ring
        _ ≤ (N : ℝ) * Real.logb 2 (A : ℝ) := mul_le_mul_of_nonneg_right hNb_real hlog_nn
    linarith
  have hbig := r1Bits_length_le hA hS
  dsimp only at hbig
  rw [hr1L] at hbig
  have hbigR : ((buildR1Data A S).bits.length : ℝ) ≤
      (((N / b + 2) * r1BlockWidth A N : ℕ) : ℝ) +
      ((A ^ b * b * bitWidth A + A ^ b * A * (2 * b + 1) * bitWidth b : ℕ) : ℝ) +
      ((A * (N / r1RankSuperSize A N + 1) * bitWidth N : ℕ) : ℝ) +
      ((A * (N / b + 1) * bitWidth (r1RankSuperSize A N) : ℕ) : ℝ) +
      ((A * r1PtrWidth A N + 4 * (N / r1SelS1 N + A) * r1PtrWidth A N : ℕ) : ℝ) +
      ((A * (N / r1SelT1 N) * r1SelS1 N * bitWidth N : ℕ) : ℝ) +
      ((3 * (N / r1SelS1 N + A) * L * bitWidth (r1SelT1 N) : ℕ) : ℝ) +
      ((A * (N / b) * r1SelS2 N * bitWidth (r1SelT1 N) : ℕ) : ℝ) := by
    have hcast : ((buildR1Data A S).bits.length : ℝ) ≤ _ := Nat.cast_le.mpr hbig
    simp only [Nat.cast_add] at hcast ⊢
    clear * - hcast; linarith
  have hr1 := hR_div _ 4 h1_fr
  have hr2 := hR_div _ 4 h2_sr
  have hr3 := hR_div _ 40 h3_br
  have hr4 := hR_div _ 20 h4_cb_sd
  have hr5 := hR_div _ 2 h5_ls
  have hr6 := hR_div _ 36 h6_md
  have hr7 := hR_div _ 48 h7_lm
  have hL2_pos : (0 : ℝ) < (L2 : ℝ) := by positivity
  clear * - hbigR h0_raw hr1 hr2 hr3 hr4 hr5 hr6 hr7 hL2_pos
  simp only [Nat.cast_ofNat, mul_div_assoc] at h0_raw hr1 hr2 hr3 hr4 hr5 hr6 hr7 ⊢
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) / (L2 : ℝ) := by positivity
  linarith

/-! ### Regime 2 Uniform Word-Space Bounds -/

private lemma r2NumNodes_sum_le {A N : ℕ} (hA : 2 ≤ A) :
    ((List.range (r2Height A N)).map fun ℓ ↦ r2NumNodes A N ℓ).sum ≤ 4 * A := by
  set B := r2Branch N; set A0 := r2TopAlpha A N; set hb := r2HeightBig A N
  have hB2 : 2 ≤ B := two_le_r2Branch N
  have htop := r2TopAlpha_bounds (N := N) hA
  have hgeo : ∀ m, ((List.range m).map fun k ↦ B ^ k).sum ≤ 2 * B ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, pow_succ]
      have h2m : 2 * B ^ m ≤ B ^ m * B := by
        rw [Nat.mul_comm 2 (B ^ m)]; exact Nat.mul_le_mul_left (B ^ m) hB2
      omega
  have hsplit : ((List.range (r2Height A N)).map fun ℓ ↦ r2NumNodes A N ℓ).sum =
      1 + A0 * ((List.range hb).map fun k ↦ B ^ k).sum := by
    rw [r2Height_eq, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [r2NumNodes_eq, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Function.comp_def]
    change 1 + ((List.range hb).map fun k ↦ A0 * B ^ k).sum = _
    rw [list_sum_map_mul_left]
  rw [hsplit]
  have h1 : A0 * ((List.range hb).map fun k ↦ B ^ k).sum ≤ A0 * (2 * B ^ hb) :=
    Nat.mul_le_mul_left A0 (hgeo hb)
  have h2 : A0 * (2 * B ^ hb) = 2 * (A0 * B ^ hb) := by ring
  have hlt : A0 * B ^ hb < 2 * A := htop.2.2.2
  clear * - h1 h2 hlt hA; omega

/-- Uniform Regime 2 bounds: for `Nat.log 2 N ≥ 2 ^ 64`, `2 ≤ A`, `L < A ^ 8`, `A ≤ L ^ 4`,
and `1 ≤ w ≤ Cw * (L + 1)`,
`N log₂ A ≤ w * r2Words ≤ N log₂ A + (30000 + 20 * Cw) * N * log₂ A / L₂`. -/
theorem r2_words_uniform {w A Cw : ℕ} {S : List ℕ} (hA : 2 ≤ A) (hS : ∀ v ∈ S, v < A)
    (hw1 : 1 ≤ w) (hwU : w ≤ Cw * (Nat.log 2 S.length + 1))
    (hL64 : 2 ^ 64 ≤ Nat.log 2 S.length) (hA_lo : Nat.log 2 S.length < A ^ 8)
    (hA_hi : A ≤ Nat.log 2 S.length ^ 4) :
    let N := S.length
    let L2 := Nat.log 2 (Nat.log 2 N)
    (N : ℝ) * Real.logb 2 (A : ℝ) ≤ ((w * r2Words w A S : ℕ) : ℝ) ∧
    ((w * r2Words w A S : ℕ) : ℝ) ≤ (N : ℝ) * Real.logb 2 (A : ℝ) +
      ((30000 + 20 * Cw : ℕ) : ℝ) * ((N : ℝ) * Real.logb 2 (A : ℝ)) / (L2 : ℝ) := by
  dsimp only
  set N := S.length; set L := Nat.log 2 N; set L2 := Nat.log 2 L
  set h := r2Height A N; set B := r2Branch N; set A0 := r2TopAlpha A N
  have hr1L : r1L N = L := max_eq_right (by omega)
  have hL2_ge : 64 ≤ L2 := by
    have h1 := Nat.log_mono_right (b := 2) hL64
    have h2 : Nat.log 2 (2 ^ 64) = 64 := Nat.log_pow (by omega) 64
    omega
  have hL2_8 : L2 ^ 8 ≤ L := (nat_pow8_le_two_pow hL2_ge).trans (Nat.pow_log_le_self 2 (by omega))
  have hh129 : h ≤ 129 := r2Height_le_129 (by rwa [hr1L])
  have htop := r2TopAlpha_bounds (N := N) hA
  have hA0_2 : 2 ≤ A0 := htop.1
  have hB2 : 2 ≤ B := two_le_r2Branch N
  have hB8 : B ^ 8 ≤ L := by
    have := r2Branch_pow8_le (N := N) (by rw [hr1L]; omega); rwa [hr1L] at this
  have hAℓ_8 : ∀ ℓ, r2LevelAlpha A N ℓ ^ 8 ≤ L := by
    intro ℓ; rw [r2LevelAlpha_eq]
    split_ifs
    · exact (Nat.pow_le_pow_left htop.2.1 8).trans hB8
    · exact hB8
  have hlog_sum : (∑ ℓ ∈ Finset.range h, Real.logb 2 (r2LevelAlpha A N ℓ : ℝ)) =
      Real.logb 2 ((A0 * B ^ r2HeightBig A N : ℕ) : ℝ) := by
    have hprod : ∀ m, (∑ k ∈ Finset.range m, Real.logb 2 (B : ℝ)) =
        Real.logb 2 ((B ^ m : ℕ) : ℝ) := by
      intro m; simp [Real.logb_pow]
    have hh_eq : h = r2HeightBig A N + 1 := rfl
    rw [hh_eq, Finset.sum_range_succ']
    simp only [r2LevelAlpha_eq, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    rw [hprod, Nat.cast_mul, Real.logb_mul (by positivity) (by positivity), add_comm]
  have hA_prod_lo : Real.logb 2 (A : ℝ) ≤ Real.logb 2 ((A0 * B ^ r2HeightBig A N : ℕ) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast htop.2.2.1)
  have hA_prod_hi :
      Real.logb 2 ((A0 * B ^ r2HeightBig A N : ℕ) : ℝ) ≤ Real.logb 2 (A : ℝ) + 1 := by
    have hlt : ((A0 * B ^ r2HeightBig A N : ℕ) : ℝ) ≤ 2 * (A : ℝ) := by
      exact_mod_cast le_of_lt htop.2.2.2
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hlt
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at h1
    linarith
  have hsum_lo : (N : ℝ) * Real.logb 2 (A : ℝ) ≤
      (((List.range h).map fun ℓ ↦ (buildR1Data (r2LevelAlpha A N ℓ)
        (r2LevelString A N S ℓ)).bits.length).sum : ℝ) := by
    have hfn : ∀ m, ((List.range m).map fun ℓ ↦ (buildR1Data (r2LevelAlpha A N ℓ)
        (r2LevelString A N S ℓ)).bits.length).sum =
        ∑ ℓ ∈ Finset.range m, (buildR1Data (r2LevelAlpha A N ℓ)
          (r2LevelString A N S ℓ)).bits.length := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, Finset.sum_range_succ, ih]
    rw [hfn, Nat.cast_sum]
    have hle : ∑ ℓ ∈ Finset.range h, (N : ℝ) * Real.logb 2 (r2LevelAlpha A N ℓ : ℝ) ≤
        ∑ ℓ ∈ Finset.range h,
          ((buildR1Data (r2LevelAlpha A N ℓ) (r2LevelString A N S ℓ)).bits.length : ℝ) := by
      apply Finset.sum_le_sum; intro ℓ hℓ
      have hℓ' : ℓ < h := Finset.mem_range.mp hℓ
      have hlen : (r2LevelString A N S ℓ).length = N := r2LevelString_length hA hS hℓ'
      have := r1_bits_ge_nlogA (A := r2LevelAlpha A N ℓ) (S := r2LevelString A N S ℓ)
        (r2LevelAlpha_bounds hA).1
      rwa [hlen] at this
    rw [← Finset.mul_sum, hlog_sum] at hle
    exact (mul_le_mul_of_nonneg_left hA_prod_lo (by positivity)).trans hle
  have hsum_hi : (((List.range h).map fun ℓ ↦ (buildR1Data (r2LevelAlpha A N ℓ)
        (r2LevelString A N S ℓ)).bits.length).sum : ℝ) ≤
      (N : ℝ) * (Real.logb 2 (A : ℝ) + 1) + 25800 * (N : ℝ) / (L2 : ℝ) := by
    have hfn : ∀ m, ((List.range m).map fun ℓ ↦ (buildR1Data (r2LevelAlpha A N ℓ)
        (r2LevelString A N S ℓ)).bits.length).sum =
        ∑ ℓ ∈ Finset.range m, (buildR1Data (r2LevelAlpha A N ℓ)
          (r2LevelString A N S ℓ)).bits.length := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, Finset.sum_range_succ, ih]
    rw [hfn, Nat.cast_sum]
    have hle : ∑ ℓ ∈ Finset.range h,
          ((buildR1Data (r2LevelAlpha A N ℓ) (r2LevelString A N S ℓ)).bits.length : ℝ) ≤
        ∑ ℓ ∈ Finset.range h, ((N : ℝ) * Real.logb 2 (r2LevelAlpha A N ℓ : ℝ) +
          200 * (N : ℝ) / (L2 : ℝ)) := by
      apply Finset.sum_le_sum; intro ℓ hℓ
      have hℓ' : ℓ < h := Finset.mem_range.mp hℓ
      have hlen : (r2LevelString A N S ℓ).length = N := r2LevelString_length hA hS hℓ'
      have h1 := r1_bits_le_uniform (A := r2LevelAlpha A N ℓ) (S := r2LevelString A N S ℓ)
        (r2LevelAlpha_bounds hA).1 (r2LevelString_lt hA hS hℓ') (by rw [hlen]; exact hL64)
        (by rw [hlen]; exact hAℓ_8 ℓ)
      dsimp only at h1; rwa [hlen] at h1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hlog_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at hle
    have hhR : (h : ℝ) ≤ 129 := by exact_mod_cast hh129
    have h1 : (h : ℝ) * (200 * (N : ℝ) / (L2 : ℝ)) ≤ 25800 * (N : ℝ) / (L2 : ℝ) := by
      calc (h : ℝ) * (200 * (N : ℝ) / (L2 : ℝ))
          ≤ 129 * (200 * (N : ℝ) / (L2 : ℝ)) := mul_le_mul_of_nonneg_right hhR (by positivity)
        _ = 25800 * (N : ℝ) / (L2 : ℝ) := by ring
    have h2 : (N : ℝ) * Real.logb 2 ((A0 * B ^ r2HeightBig A N : ℕ) : ℝ) ≤
        (N : ℝ) * (Real.logb 2 (A : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hA_prod_hi (by positivity)
    linarith
  have hw_lo : (((List.range h).map fun ℓ ↦ (buildR1Data (r2LevelAlpha A N ℓ)
      (r2LevelString A N S ℓ)).bits.length).sum) ≤ w * r2Words w A S := by
    have h1 : ∀ l : List ℕ, (l.map fun ℓ ↦ (buildR1Data (r2LevelAlpha A N ℓ)
        (r2LevelString A N S ℓ)).bits.length).sum ≤
        w * (l.map fun ℓ ↦ r1Words w (r2LevelAlpha A N ℓ) (r2LevelString A N S ℓ)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, r1Words_eq]
        have hm := rs_m_le_wordCount_mul (m := (buildR1Data (r2LevelAlpha A N a)
          (r2LevelString A N S a)).bits.length) hw1
        have hmul : w * (28 + wordCount w (buildR1Data (r2LevelAlpha A N a)
            (r2LevelString A N S a)).bits.length +
            (as.map fun ℓ ↦ 28 + wordCount w (buildR1Data (r2LevelAlpha A N ℓ)
              (r2LevelString A N S ℓ)).bits.length).sum) =
            w * 28 + w * wordCount w (buildR1Data (r2LevelAlpha A N a)
              (r2LevelString A N S a)).bits.length +
            w * (as.map fun ℓ ↦ r1Words w (r2LevelAlpha A N ℓ)
              (r2LevelString A N S ℓ)).sum := by simp only [r1Words_eq]; ring
        omega
    have h2 : ((List.range h).map fun ℓ ↦ r1Words w (r2LevelAlpha A N ℓ)
        (r2LevelString A N S ℓ)).sum ≤ r2Words w A S := by
      rw [r2Words_eq, r2NSAddr_eq, r2R1Addr_eq]
      change ((List.range h).map fun ℓ ↦ r1Words w (r2LevelAlpha A N ℓ)
        (r2LevelString A N S ℓ)).sum ≤
        0 + 5 + 3 * h + 1 +
        ((List.range h).map fun ℓ ↦ r1Words w (r2LevelAlpha A N ℓ)
          (r2LevelString A N S ℓ)).sum +
        ((List.range h).map fun ℓ ↦ r2NumNodes A N ℓ).sum
      omega
    exact (h1 (List.range h)).trans (Nat.mul_le_mul_left w h2)
  refine ⟨hsum_lo.trans (by exact_mod_cast hw_lo), ?_⟩
  have hwm := r2Words_mul_le w A S hw1
  have hlogA_ge : (L2 : ℝ) / 8 ≤ Real.logb 2 (A : ℝ) := by
    have hlt : (2 : ℝ) ^ L2 < (A : ℝ) ^ 8 := by
      have h1 : 2 ^ L2 ≤ L := Nat.pow_log_le_self 2 (by omega)
      exact_mod_cast lt_of_le_of_lt h1 hA_lo
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) (le_of_lt hlt)
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
    norm_num at hle; linarith
  have hlogA_ge1 : (1 : ℝ) ≤ Real.logb 2 (A : ℝ) := by
    have : (64 : ℝ) ≤ (L2 : ℝ) := by exact_mod_cast hL2_ge
    linarith
  have hhdr_nat : w * (5 + 3 * h + 1 + 28 * h +
      ((List.range h).map fun ℓ ↦ r2NumNodes A N ℓ).sum + h) * L2 ≤ 20 * Cw * N := by
    have hns : ((List.range h).map fun ℓ ↦ r2NumNodes A N ℓ).sum ≤ 4 * A :=
      r2NumNodes_sum_le (N := N) hA
    have hsum_w : 5 + 3 * h + 1 + 28 * h +
        ((List.range h).map fun ℓ ↦ r2NumNodes A N ℓ).sum + h ≤ 5 * L ^ 4 := by
      have h4200 : 4200 ≤ L ^ 4 := by
        have h1 : 2 ^ 16 ≤ L := le_trans (by norm_num) hL64
        have h2 : L ≤ L ^ 4 := Nat.le_self_pow (by omega : 4 ≠ 0) L
        clear * - h1 h2; omega
      clear * - hns h4200 hh129 hA_hi; omega
    have hL6_le_N : L ^ 5 * L2 ≤ N := by
      have hL_lt : L < 2 ^ (L2 + 1) := Nat.lt_pow_succ_log_self (by omega) L
      have h1 : L ^ 6 < 2 ^ (6 * (L2 + 1)) := by
        have := Nat.pow_lt_pow_left hL_lt (by omega : 6 ≠ 0)
        rw [← pow_mul, Nat.mul_comm] at this; exact this
      have hexp : 6 * (L2 + 1) ≤ L := by
        have : L2 ^ 2 ≤ L := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 8)) hL2_8
        nlinarith
      have hN0 : N ≠ 0 := by
        intro h0; dsimp only [L] at hL64; rw [h0, Nat.log_zero_right] at hL64
        exact absurd hL64 (by norm_num)
      have hL6 : L ^ 6 ≤ N :=
        (le_of_lt h1).trans ((Nat.pow_le_pow_right (by omega) hexp).trans
          (Nat.pow_log_le_self 2 hN0))
      have : L ^ 5 * L2 ≤ L ^ 6 := by
        calc L ^ 5 * L2 ≤ L ^ 5 * L := Nat.mul_le_mul_left _ (Nat.log_le_self 2 L)
          _ = L ^ 6 := by ring
      exact this.trans hL6
    have hw_2L : w ≤ 2 * Cw * L := by
      calc w ≤ Cw * (L + 1) := hwU
        _ ≤ Cw * (2 * L) := Nat.mul_le_mul_left Cw (by omega)
        _ = 2 * Cw * L := by ring
    calc w * (5 + 3 * h + 1 + 28 * h +
            ((List.range h).map fun ℓ ↦ r2NumNodes A N ℓ).sum + h) * L2
        ≤ (2 * Cw * L) * (5 * L ^ 4) * L2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hw_2L hsum_w)
      _ = 10 * Cw * (L ^ 5 * L2) := by ring
      _ ≤ 10 * Cw * N := Nat.mul_le_mul_left _ hL6_le_N
      _ ≤ 20 * Cw * N := Nat.mul_le_mul_right N (Nat.mul_le_mul_right Cw (by omega))
  have hhdr_R : ((w * (5 + 3 * h + 1 + 28 * h +
      ((List.range h).map fun ℓ ↦ r2NumNodes A N ℓ).sum + h) : ℕ) : ℝ) ≤
      (20 * Cw : ℝ) * (N : ℝ) / (L2 : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (L2 : ℝ))]
    exact_mod_cast hhdr_nat
  have hwm_split : w * r2Words w A S ≤
      ((List.range h).map fun ℓ ↦ (buildR1Data (r2LevelAlpha A N ℓ)
        (r2LevelString A N S ℓ)).bits.length).sum +
      w * (5 + 3 * h + 1 + 28 * h +
        ((List.range h).map fun ℓ ↦ r2NumNodes A N ℓ).sum + h) := by
    rw [r2Bits_eq] at hwm
    change w * r2Words w A S ≤
      ((List.range h).map fun ℓ ↦ (buildR1Data (r2LevelAlpha A N ℓ)
        (r2LevelString A N S ℓ)).bits.length).sum +
      w * (5 + 3 * h + 1 + 28 * h + ((List.range h).map fun ℓ ↦ r2NumNodes A N ℓ).sum) +
      w * h at hwm
    have heq : w * (5 + 3 * h + 1 + 28 * h +
        ((List.range h).map fun ℓ ↦ r2NumNodes A N ℓ).sum + h) =
        w * (5 + 3 * h + 1 + 28 * h +
          ((List.range h).map fun ℓ ↦ r2NumNodes A N ℓ).sum) + w * h := by ring
    clear * - hwm heq; omega
  have hwm_R : ((w * r2Words w A S : ℕ) : ℝ) ≤
      (N : ℝ) * Real.logb 2 (A : ℝ) + (N : ℝ) +
      (25800 + 20 * (Cw : ℝ)) * (N : ℝ) / (L2 : ℝ) := by
    have h1 : ((w * r2Words w A S : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr hwm_split
    rw [Nat.cast_add] at h1
    have hring : 25800 * (N : ℝ) / (L2 : ℝ) + (20 * (Cw : ℝ)) * (N : ℝ) / (L2 : ℝ) =
        (25800 + 20 * (Cw : ℝ)) * (N : ℝ) / (L2 : ℝ) := by ring
    clear * - h1 hsum_hi hhdr_R hring; linarith
  have hN_le : (N : ℝ) ≤ 8 * ((N : ℝ) * Real.logb 2 (A : ℝ)) / (L2 : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (L2 : ℝ))]
    nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
  have hN_div_le : (N : ℝ) / (L2 : ℝ) ≤ ((N : ℝ) * Real.logb 2 (A : ℝ)) / (L2 : ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]) (by positivity)
  have hL2_pos : (0 : ℝ) < (L2 : ℝ) := by positivity
  have h1 : (25800 + 20 * (Cw : ℝ)) * (N : ℝ) / (L2 : ℝ) =
      (25800 + 20 * (Cw : ℝ)) * ((N : ℝ) / (L2 : ℝ)) := by ring
  have h2 : (25800 + 20 * (Cw : ℝ)) * ((N : ℝ) / (L2 : ℝ)) ≤
      (25800 + 20 * (Cw : ℝ)) * (((N : ℝ) * Real.logb 2 (A : ℝ)) / (L2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hN_div_le (by positivity)
  have h3 : 8 * ((N : ℝ) * Real.logb 2 (A : ℝ)) / (L2 : ℝ) +
      (25800 + 20 * (Cw : ℝ)) * (((N : ℝ) * Real.logb 2 (A : ℝ)) / (L2 : ℝ)) =
      (25808 + 20 * (Cw : ℝ)) * ((N : ℝ) * Real.logb 2 (A : ℝ)) / (L2 : ℝ) := by ring
  have h4 : (25808 + 20 * (Cw : ℝ)) * ((N : ℝ) * Real.logb 2 (A : ℝ)) / (L2 : ℝ) ≤
      ((30000 + 20 * Cw : ℕ) : ℝ) * ((N : ℝ) * Real.logb 2 (A : ℝ)) / (L2 : ℝ) := by
    apply div_le_div_of_nonneg_right _ hL2_pos.le
    push_cast
    nlinarith [show (0 : ℝ) ≤ (N : ℝ) * Real.logb 2 (A : ℝ) by positivity]
  clear * - hwm_R hN_le h1 h2 h3 h4; linarith

end Papers.arxiv_2311_02427
