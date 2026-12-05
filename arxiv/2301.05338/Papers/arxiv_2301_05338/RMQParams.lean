module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Conte, Nicola Cotumaccio, Travis
   Gagie, Giovanni Manzini, Nicola Prezza, Marinella Sciortino, "Computing matching statistics
   on Wheeler DFAs", arXiv:2301.05338, https://arxiv.org/abs/2301.05338. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2301_05338.RMQCore
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Succinct RMQ Parameters, `o(n)` Bit-Overhead Asymptotics, and Bit Augmentation

Parameters, `o(n)` bit-space proof, and flat bitstring construction `rmqAugBits` for the
`2n + o(n)`-bit RMQ data structure of Lemma 5 (`\label{lem:rmq}`, `main.tex:322-328`):

- Block parameters `rmqB`, `rmqK`, `rmqNumMicro`, `rmqNumSuper`, and word/field widths
  `rmqWordWidth`, `rmqWidthB`, `rmqWidthK`, `rmqWidthN`.
- `rmqExtraBits_isLittleO`: unconditional proof that `rmqExtraBits n = o(n)` as `n → ∞`.
- `rmqAugBits A : List Bool`: 4-component flat bitstring packing micro-block `2b`-bit Cartesian
  codes, `T_micro`, in-superblock sparse tables, and the top-level sparse table, together with
  `length_rmqAugBits_le : (rmqAugBits A).length ≤ 2 * n + rmqExtraBits n`.
-/

public section

namespace Papers.arxiv_2301_05338

universe u

/-! ### 1. Block Parameters and Word-Width Bounds -/

section Params

/-- Threshold separating the small-`n` direct table from the 3-level succinct scheme. -/
def rmqSmallThreshold : ℕ := 256

/-- Micro-block size `b = ⌊(log₂ n) / 4⌋`. -/
def rmqB (n : ℕ) : ℕ := Nat.log 2 n / 4

/-- Number of micro-blocks per superblock `k = (⌊log₂ n⌋)²`. -/
def rmqK (n : ℕ) : ℕ := (Nat.log 2 n) ^ 2

/-- Number of micro-blocks `⌈n / b⌉`. -/
def rmqNumMicro (n : ℕ) : ℕ := (n + rmqB n - 1) / rmqB n

/-- Number of superblocks `⌈mMicro / k⌉`. -/
def rmqNumSuper (n : ℕ) : ℕ := (rmqNumMicro n + rmqK n - 1) / rmqK n

/-- Machine word width `w = max 1 ⌈log₂ (n + 1)⌉` for bit-slice reads. -/
def rmqWordWidth (n : ℕ) : ℕ := max 1 (Nat.clog 2 (n + 1))

/-- Bit width for in-micro-block offsets `< b`. -/
def rmqWidthB (n : ℕ) : ℕ := max 1 (Nat.clog 2 (rmqB n))

/-- Bit width for in-superblock micro-block indices `< k`. -/
def rmqWidthK (n : ℕ) : ℕ := max 1 (Nat.clog 2 (rmqK n))

/-- Bit width for global indices `< n`. -/
def rmqWidthN (n : ℕ) : ℕ := max 1 (Nat.clog 2 n)

private theorem sq_le_two_pow {t : ℕ} (ht : 4 ≤ t) : t ^ 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have h1 : (t + 1) ^ 2 ≤ 2 * t ^ 2 := by nlinarith
    calc (t + 1) ^ 2 ≤ 2 * t ^ 2 := h1
      _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (t + 1) := by rw [pow_succ, Nat.mul_comm]

private theorem pow4_le_two_pow {t : ℕ} (ht : 16 ≤ t) : t ^ 4 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have hstep : ∀ k : ℕ, 16 * t ^ k ≤ t ^ (k + 1) := fun k ↦ by
      rw [pow_succ, Nat.mul_comm (t ^ k) t]; exact Nat.mul_le_mul_right _ ht
    have h3 : 16 * t ^ 3 ≤ t ^ 4 := hstep 3
    have h2 : 16 * t ^ 2 ≤ t ^ 3 := hstep 2
    have h1 : 16 * t ^ 1 ≤ t ^ 2 := hstep 1
    have h0 : 16 ≤ t ^ 1 := by simpa using ht
    have hexp : (t + 1) ^ 4 = t ^ 4 + 4 * t ^ 3 + 6 * t ^ 2 + 4 * t ^ 1 + 1 := by ring
    have hle : (t + 1) ^ 4 ≤ 2 * t ^ 4 := by
      rw [hexp]; omega
    calc (t + 1) ^ 4 ≤ 2 * t ^ 4 := hle
      _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (t + 1) := by rw [pow_succ, Nat.mul_comm]

private theorem pow8_le_two_pow {t : ℕ} (ht : 44 ≤ t) : t ^ 8 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have hstep : ∀ k : ℕ, 44 * t ^ k ≤ t ^ (k + 1) := fun k ↦ by
      rw [pow_succ, Nat.mul_comm (t ^ k) t]; exact Nat.mul_le_mul_right _ ht
    have h7 : 44 * t ^ 7 ≤ t ^ 8 := hstep 7
    have h6 : 44 * t ^ 6 ≤ t ^ 7 := hstep 6
    have h5 : 44 * t ^ 5 ≤ t ^ 6 := hstep 5
    have h4 : 44 * t ^ 4 ≤ t ^ 5 := hstep 4
    have h3 : 44 * t ^ 3 ≤ t ^ 4 := hstep 3
    have h2 : 44 * t ^ 2 ≤ t ^ 3 := hstep 2
    have h1 : 44 * t ^ 1 ≤ t ^ 2 := hstep 1
    have h0 : 44 ≤ t ^ 1 := by simpa using ht
    have hexp : (t + 1) ^ 8 =
        t ^ 8 + 8 * t ^ 7 + 28 * t ^ 6 + 56 * t ^ 5 + 70 * t ^ 4 +
          56 * t ^ 3 + 28 * t ^ 2 + 8 * t ^ 1 + 1 := by ring
    have hle : (t + 1) ^ 8 ≤ 2 * t ^ 8 := by rw [hexp]; omega
    calc (t + 1) ^ 8 ≤ 2 * t ^ 8 := hle
      _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (t + 1) := by rw [pow_succ, Nat.mul_comm]

private theorem log_ge_eight_of_large {n : ℕ} (hn : rmqSmallThreshold ≤ n) : 8 ≤ Nat.log 2 n :=
  (Nat.le_log_iff_pow_le (by decide) (by unfold rmqSmallThreshold at hn; omega)).mpr
    (by unfold rmqSmallThreshold at hn; omega)

/-- For `n ≥ 256`, `2 ≤ rmqB n`. -/
theorem two_le_rmqB {n : ℕ} (hn : rmqSmallThreshold ≤ n) : 2 ≤ rmqB n := by
  have := log_ge_eight_of_large hn
  unfold rmqB; omega

/-- For `n ≥ 256`, `64 ≤ rmqK n`. -/
theorem sixtyfour_le_rmqK {n : ℕ} (hn : rmqSmallThreshold ≤ n) : 64 ≤ rmqK n := by
  have h := log_ge_eight_of_large hn
  unfold rmqK
  nlinarith

/-- For `n ≥ 256`, `rmqK n ≤ n`. -/
theorem rmqK_le_n {n : ℕ} (hn : rmqSmallThreshold ≤ n) : rmqK n ≤ n := by
  have h8 := log_ge_eight_of_large hn
  unfold rmqK
  exact (sq_le_two_pow (by omega)).trans
    (Nat.pow_log_le_self 2 (by unfold rmqSmallThreshold at hn; omega))

/-- For `n ≥ 256`, `rmqB n ≤ n`. -/
theorem rmqB_le_n {n : ℕ} (hn : rmqSmallThreshold ≤ n) : rmqB n ≤ n := by
  have h1 : rmqB n ≤ rmqK n := by
    unfold rmqB rmqK
    have hsq : Nat.log 2 n ≤ (Nat.log 2 n) ^ 2 := Nat.le_self_pow (by decide) _
    omega
  exact h1.trans (rmqK_le_n hn)

/-- For `n ≥ 256`, `2 * rmqB n ≤ rmqWordWidth n`. -/
theorem two_mul_rmqB_le_wordWidth {n : ℕ} (hn : rmqSmallThreshold ≤ n) :
    2 * rmqB n ≤ rmqWordWidth n := by
  have hlog : 2 * rmqB n ≤ Nat.log 2 n := by unfold rmqB; omega
  have hclog : Nat.log 2 n ≤ Nat.clog 2 (n + 1) := by
    by_contra hlt
    have h1 : Nat.clog 2 (n + 1) < Nat.log 2 n := Nat.lt_of_not_ge hlt
    have h2 : 2 ^ Nat.clog 2 (n + 1) < 2 ^ Nat.log 2 n :=
      Nat.pow_lt_pow_right (by decide) h1
    have h3 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
    have h4 : 2 ^ Nat.log 2 n ≤ n :=
      Nat.pow_log_le_self 2 (by unfold rmqSmallThreshold at hn; omega)
    omega
  unfold rmqWordWidth
  exact le_trans (hlog.trans hclog) (le_max_right _ _)

/-- `rmqWidthB n ≤ rmqWordWidth n` for `n ≥ 256`. -/
theorem rmqWidthB_le_wordWidth {n : ℕ} (hn : rmqSmallThreshold ≤ n) :
    rmqWidthB n ≤ rmqWordWidth n := by
  unfold rmqWidthB rmqWordWidth
  exact max_le_max_left 1 (Nat.clog_mono_right 2 ((rmqB_le_n hn).trans (Nat.le_succ n)))

/-- `rmqWidthK n ≤ rmqWordWidth n` for `n ≥ 256`. -/
theorem rmqWidthK_le_wordWidth {n : ℕ} (hn : rmqSmallThreshold ≤ n) :
    rmqWidthK n ≤ rmqWordWidth n := by
  unfold rmqWidthK rmqWordWidth
  exact max_le_max_left 1 (Nat.clog_mono_right 2 ((rmqK_le_n hn).trans (Nat.le_succ n)))

/-- `rmqWidthN n ≤ rmqWordWidth n` for every `n`. -/
theorem rmqWidthN_le_wordWidth (n : ℕ) : rmqWidthN n ≤ rmqWordWidth n := by
  unfold rmqWidthN rmqWordWidth
  exact max_le_max_left 1 (Nat.clog_mono_right 2 (Nat.le_succ n))

/-- `1 ≤ rmqWordWidth n` for every `n`. -/
theorem one_le_rmqWordWidth (n : ℕ) : 1 ≤ rmqWordWidth n := by
  unfold rmqWordWidth
  exact le_max_left 1 _

/-- Every `x < m` satisfies `x < 2 ^ max 1 (Nat.clog 2 m)`. -/
theorem lt_two_pow_width {x m : ℕ} (hx : x < m) : x < 2 ^ max 1 (Nat.clog 2 m) := by
  calc x < m := hx
    _ ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by decide) m
    _ ≤ 2 ^ max 1 (Nat.clog 2 m) := Nat.pow_le_pow_right (by decide) (le_max_right _ _)

/-- `max 1 (Nat.clog 2 m) ≤ Nat.log 2 m + 1` for all `m`. -/
theorem max_one_clog_le_log_succ (m : ℕ) : max 1 (Nat.clog 2 m) ≤ Nat.log 2 m + 1 := by
  apply max_le (by omega)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact (Nat.clog_le_iff_le_pow (by decide)).mpr
      (le_of_lt (Nat.lt_pow_succ_log_self (by decide) m))

/-- Upper bound `rmqNumMicro n ≤ n / rmqB n + 1` for `n ≥ 256`. -/
theorem rmqNumMicro_le_div_succ {n : ℕ} (hn : rmqSmallThreshold ≤ n) :
    rmqNumMicro n ≤ n / rmqB n + 1 := by
  have hb_pos : 0 < rmqB n := lt_of_lt_of_le (by decide) (two_le_rmqB hn)
  unfold rmqNumMicro
  apply Nat.lt_succ_iff.mp
  apply Nat.div_lt_of_lt_mul
  have hdiv := Nat.div_add_mod n (rmqB n)
  have hmod := Nat.mod_lt n hb_pos
  have hmul : rmqB n * (n / rmqB n + 1).succ = rmqB n * (n / rmqB n) + 2 * rmqB n := by
    rw [Nat.succ_eq_add_one]; ring
  rw [hmul]; omega

/-- Upper bound `rmqNumSuper n * rmqK n ≤ rmqNumMicro n + rmqK n`. -/
theorem rmqNumSuper_mul_le (n : ℕ) :
    rmqNumSuper n * rmqK n ≤ rmqNumMicro n + rmqK n := by
  unfold rmqNumSuper
  have h := Nat.div_mul_le_self (rmqNumMicro n + rmqK n - 1) (rmqK n)
  omega

/-- Upper bound `rmqNumSuper n ≤ n / (rmqB n * rmqK n) + 2` for `n ≥ 256`. -/
theorem rmqNumSuper_le_div_add_two {n : ℕ} (hn : rmqSmallThreshold ≤ n) :
    rmqNumSuper n ≤ n / (rmqB n * rmqK n) + 2 := by
  have hk_pos : 0 < rmqK n := lt_of_lt_of_le (by decide) (sixtyfour_le_rmqK hn)
  have hm := rmqNumMicro_le_div_succ hn
  unfold rmqNumSuper
  have h1 : rmqNumMicro n + rmqK n - 1 ≤ n / rmqB n + rmqK n := by omega
  have h2 : (rmqNumMicro n + rmqK n - 1) / rmqK n ≤ (n / rmqB n + rmqK n) / rmqK n :=
    Nat.div_le_div_right h1
  rw [Nat.add_div_right _ hk_pos, Nat.div_div_eq_div_mul] at h2
  omega

/-- Bit offset of `T_micro` (Component 2) inside `rmqAugBits`. -/
def rmqOff2 (n : ℕ) : ℕ := rmqNumMicro n * (2 * rmqB n)

/-- Bit offset of in-superblock sparse tables (Component 3) inside `rmqAugBits`. -/
def rmqOff3 (n : ℕ) : ℕ :=
  rmqOff2 n + (2 ^ (2 * rmqB n) * rmqB n * rmqB n) * rmqWidthB n

/-- Bit offset of the top-level sparse table (Component 4) inside `rmqAugBits`. -/
def rmqOff4 (n : ℕ) : ℕ :=
  rmqOff3 n + (rmqNumSuper n * (sparseLevels (rmqK n) * rmqK n)) * rmqWidthK n

/-- Extra bits beyond `2n` used by `rmqAugBits` (`o(n)`). -/
def rmqExtraBits (n : ℕ) : ℕ :=
  if n < rmqSmallThreshold then
    n * n * rmqWidthN n
  else
    2 * rmqB n
      + (2 ^ (2 * rmqB n) * rmqB n * rmqB n) * rmqWidthB n
      + (rmqNumSuper n * (sparseLevels (rmqK n) * rmqK n)) * rmqWidthK n
      + (sparseLevels (rmqNumSuper n) * rmqNumSuper n) * rmqWidthN n

private theorem term1_o_n {K n : ℕ} (hLM : max 64 (2 ^ 20 * K ^ 2) ≤ Nat.log 2 n)
    (hL8 : (Nat.log 2 n) ^ 8 ≤ n) :
    4 * K * (2 * rmqB n) ≤ n := by
  have hL64 : 64 ≤ Nat.log 2 n := le_trans (le_max_left _ _) hLM
  have hLK : 2 ^ 20 * K ^ 2 ≤ Nat.log 2 n := le_trans (le_max_right _ _) hLM
  have hb_le : rmqB n ≤ Nat.log 2 n := by unfold rmqB; omega
  have h8K : 8 * K ≤ Nat.log 2 n := by nlinarith
  have hL2 : (Nat.log 2 n) ^ 2 ≤ (Nat.log 2 n) ^ 8 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  calc 4 * K * (2 * rmqB n) = (8 * K) * rmqB n := by ring
    _ ≤ Nat.log 2 n * Nat.log 2 n := Nat.mul_le_mul h8K hb_le
    _ = (Nat.log 2 n) ^ 2 := by ring
    _ ≤ n := hL2.trans hL8

private theorem term2_o_n {K n : ℕ} (hLM : max 64 (2 ^ 20 * K ^ 2) ≤ Nat.log 2 n)
    (hpowL : 2 ^ Nat.log 2 n ≤ n) (hL8 : (Nat.log 2 n) ^ 8 ≤ n) :
    4 * K * ((2 ^ (2 * rmqB n) * rmqB n * rmqB n) * rmqWidthB n) ≤ n := by
  have hL64 : 64 ≤ Nat.log 2 n := le_trans (le_max_left _ _) hLM
  have hLK : 2 ^ 20 * K ^ 2 ≤ Nat.log 2 n := le_trans (le_max_right _ _) hLM
  have hb_le : rmqB n ≤ Nat.log 2 n := by unfold rmqB; omega
  have h4b : 4 * rmqB n ≤ Nat.log 2 n := by unfold rmqB; omega
  have hwb : rmqWidthB n ≤ Nat.log 2 n := by
    have h1 := max_one_clog_le_log_succ (rmqB n)
    have h2 : Nat.log 2 (rmqB n) ≤ rmqB n := Nat.log_le_self 2 (rmqB n)
    unfold rmqWidthB; omega
  have hpow2b : (2 ^ (2 * rmqB n)) ^ 2 ≤ n := by
    calc (2 ^ (2 * rmqB n)) ^ 2 = 2 ^ (4 * rmqB n) := by rw [← pow_mul]; congr 1; omega
      _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) h4b
      _ ≤ n := hpowL
  have hprod : rmqB n * rmqB n * rmqWidthB n ≤ (Nat.log 2 n) ^ 3 := by
    calc rmqB n * rmqB n * rmqWidthB n
        ≤ Nat.log 2 n * Nat.log 2 n * Nat.log 2 n :=
          Nat.mul_le_mul (Nat.mul_le_mul hb_le hb_le) hwb
      _ = (Nat.log 2 n) ^ 3 := by ring
  have h16K : 16 * K ^ 2 ≤ (Nat.log 2 n) ^ 2 := by nlinarith
  have hcoeff : (4 * K * (rmqB n * rmqB n * rmqWidthB n)) ^ 2 ≤ (Nat.log 2 n) ^ 8 := by
    have h1 : 4 * K * (rmqB n * rmqB n * rmqWidthB n) ≤ 4 * K * (Nat.log 2 n) ^ 3 :=
      Nat.mul_le_mul_left _ hprod
    calc (4 * K * (rmqB n * rmqB n * rmqWidthB n)) ^ 2
        ≤ (4 * K * (Nat.log 2 n) ^ 3) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (16 * K ^ 2) * (Nat.log 2 n) ^ 6 := by ring
      _ ≤ (Nat.log 2 n) ^ 2 * (Nat.log 2 n) ^ 6 := Nat.mul_le_mul_right _ h16K
      _ = (Nat.log 2 n) ^ 8 := by ring
  have hsq : (4 * K * ((2 ^ (2 * rmqB n) * rmqB n * rmqB n) * rmqWidthB n)) ^ 2 ≤ n ^ 2 := by
    have heq : 4 * K * ((2 ^ (2 * rmqB n) * rmqB n * rmqB n) * rmqWidthB n) =
        2 ^ (2 * rmqB n) * (4 * K * (rmqB n * rmqB n * rmqWidthB n)) := by ring
    rw [heq, mul_pow]
    calc (2 ^ (2 * rmqB n)) ^ 2 * (4 * K * (rmqB n * rmqB n * rmqWidthB n)) ^ 2
        ≤ n * (Nat.log 2 n) ^ 8 := Nat.mul_le_mul hpow2b hcoeff
      _ ≤ n * n := Nat.mul_le_mul_left n hL8
      _ = n ^ 2 := by ring
  nlinarith

private theorem term3_o_n {K n : ℕ} (hK : 1 ≤ K) (hn : rmqSmallThreshold ≤ n)
    (hLM : max 64 (2 ^ 20 * K ^ 2) ≤ Nat.log 2 n) (hL8 : (Nat.log 2 n) ^ 8 ≤ n) :
    4 * K * ((rmqNumSuper n * (sparseLevels (rmqK n) * rmqK n)) * rmqWidthK n) ≤ n := by
  have hL64 : 64 ≤ Nat.log 2 n := le_trans (le_max_left _ _) hLM
  have hLK : 2 ^ 20 * K ^ 2 ≤ Nat.log 2 n := le_trans (le_max_right _ _) hLM
  have ht16 : 16 ≤ Nat.log 2 (Nat.log 2 n) := by
    have h216 : 2 ^ 16 ≤ Nat.log 2 n := by
      have hK2 : 1 ≤ K ^ 2 := by nlinarith
      have : 2 ^ 16 ≤ 2 ^ 20 * K ^ 2 := by nlinarith
      omega
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h216
  have hs_le : sparseLevels (rmqK n) ≤ 4 * Nat.log 2 (Nat.log 2 n) := by
    have hlogk : Nat.log 2 (rmqK n) ≤ 2 * Nat.log 2 (Nat.log 2 n) + 1 := by
      have hlt : rmqK n < 2 ^ (2 * Nat.log 2 (Nat.log 2 n) + 2) := by
        have hLlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 n)
        calc rmqK n = Nat.log 2 n * Nat.log 2 n := by unfold rmqK; ring
          _ < 2 ^ (Nat.log 2 (Nat.log 2 n) + 1) * 2 ^ (Nat.log 2 (Nat.log 2 n) + 1) :=
              Nat.mul_lt_mul'' hLlt hLlt
          _ = 2 ^ (2 * Nat.log 2 (Nat.log 2 n) + 2) := by rw [← pow_add]; congr 1; omega
      have hk_pos : 0 < rmqK n := lt_of_lt_of_le (by decide) (sixtyfour_le_rmqK hn)
      exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt)
    rw [sparseLevels_eq]; omega
  have hs4 : (sparseLevels (rmqK n)) ^ 4 ≤ 256 * Nat.log 2 n := by
    have hpow : (Nat.log 2 (Nat.log 2 n)) ^ 4 ≤ Nat.log 2 n :=
      (pow4_le_two_pow ht16).trans (Nat.pow_log_le_self 2 (by omega))
    calc (sparseLevels (rmqK n)) ^ 4
        ≤ (4 * Nat.log 2 (Nat.log 2 n)) ^ 4 := Nat.pow_le_pow_left hs_le 4
      _ = 256 * (Nat.log 2 (Nat.log 2 n)) ^ 4 := by ring
      _ ≤ 256 * Nat.log 2 n := Nat.mul_le_mul_left 256 hpow
  have h64Ks : 64 * K * (sparseLevels (rmqK n)) ^ 2 ≤ Nat.log 2 n := by
    have hsq : (64 * K * (sparseLevels (rmqK n)) ^ 2) ^ 2 ≤ (Nat.log 2 n) ^ 2 := by
      calc (64 * K * (sparseLevels (rmqK n)) ^ 2) ^ 2
          = 4096 * K ^ 2 * (sparseLevels (rmqK n)) ^ 4 := by ring
        _ ≤ 4096 * K ^ 2 * (256 * Nat.log 2 n) := Nat.mul_le_mul_left _ hs4
        _ = (2 ^ 20 * K ^ 2) * Nat.log 2 n := by ring
        _ ≤ Nat.log 2 n * Nat.log 2 n := Nat.mul_le_mul_right _ hLK
        _ = (Nat.log 2 n) ^ 2 := by ring
    nlinarith
  have h8Ks : 8 * K * (sparseLevels (rmqK n)) ^ 2 ≤ rmqB n := by
    have heq : 64 * K * (sparseLevels (rmqK n)) ^ 2 =
        8 * (8 * K * (sparseLevels (rmqK n)) ^ 2) := by ring
    unfold rmqB; omega
  have hdiv : 4 * K * (sparseLevels (rmqK n)) ^ 2 * (n / rmqB n) ≤ n / 2 := by
    have h1 : 8 * K * (sparseLevels (rmqK n)) ^ 2 * (n / rmqB n) ≤ rmqB n * (n / rmqB n) :=
      Nat.mul_le_mul_right _ h8Ks
    have h2 : rmqB n * (n / rmqB n) ≤ n := Nat.mul_div_le n (rmqB n)
    have heq : 8 * K * (sparseLevels (rmqK n)) ^ 2 * (n / rmqB n) =
        2 * (4 * K * (sparseLevels (rmqK n)) ^ 2 * (n / rmqB n)) := by ring
    omega
  have hrem : 4 * K * (sparseLevels (rmqK n)) ^ 2 * (1 + rmqK n) ≤ n / 2 := by
    have h1 : 4 * K * (sparseLevels (rmqK n)) ^ 2 ≤ Nat.log 2 n := by
      have heq : 64 * K * (sparseLevels (rmqK n)) ^ 2 =
          16 * (4 * K * (sparseLevels (rmqK n)) ^ 2) := by ring
      omega
    have h2 : 1 + rmqK n ≤ 2 * (Nat.log 2 n) ^ 2 := by unfold rmqK; nlinarith
    have h3 : 4 * (Nat.log 2 n) ^ 3 ≤ (Nat.log 2 n) ^ 8 := by
      have h4 : 4 ≤ (Nat.log 2 n) ^ 5 := by
        have : 64 ≤ Nat.log 2 n := hL64
        calc 4 ≤ 64 := by decide
          _ ≤ Nat.log 2 n := this
          _ ≤ (Nat.log 2 n) ^ 5 := Nat.le_self_pow (by decide) _
      calc 4 * (Nat.log 2 n) ^ 3 ≤ (Nat.log 2 n) ^ 5 * (Nat.log 2 n) ^ 3 :=
            Nat.mul_le_mul_right _ h4
        _ = (Nat.log 2 n) ^ 8 := by ring
    have h4 : 4 * K * (sparseLevels (rmqK n)) ^ 2 * (1 + rmqK n) ≤ 2 * (Nat.log 2 n) ^ 3 := by
      calc 4 * K * (sparseLevels (rmqK n)) ^ 2 * (1 + rmqK n)
          ≤ Nat.log 2 n * (2 * (Nat.log 2 n) ^ 2) := Nat.mul_le_mul h1 h2
        _ = 2 * (Nat.log 2 n) ^ 3 := by ring
    omega
  have hwk : rmqWidthK n ≤ sparseLevels (rmqK n) := max_one_clog_le_log_succ (rmqK n)
  have hstep1 : (rmqNumSuper n * (sparseLevels (rmqK n) * rmqK n)) * rmqWidthK n ≤
      (n / rmqB n + (1 + rmqK n)) * (sparseLevels (rmqK n)) ^ 2 := by
    have hrearr : (rmqNumSuper n * (sparseLevels (rmqK n) * rmqK n)) * rmqWidthK n =
        (rmqNumSuper n * rmqK n) * (sparseLevels (rmqK n) * rmqWidthK n) := by ring
    rw [hrearr]
    have hA : rmqNumSuper n * rmqK n ≤ n / rmqB n + (1 + rmqK n) := by
      have h1 := rmqNumSuper_mul_le n
      have h2 := rmqNumMicro_le_div_succ hn
      omega
    have hB : sparseLevels (rmqK n) * rmqWidthK n ≤ (sparseLevels (rmqK n)) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left _ hwk
    exact Nat.mul_le_mul hA hB
  calc 4 * K * ((rmqNumSuper n * (sparseLevels (rmqK n) * rmqK n)) * rmqWidthK n)
      ≤ 4 * K * ((n / rmqB n + (1 + rmqK n)) * (sparseLevels (rmqK n)) ^ 2) :=
        Nat.mul_le_mul_left _ hstep1
    _ = 4 * K * (sparseLevels (rmqK n)) ^ 2 * (n / rmqB n) +
        4 * K * (sparseLevels (rmqK n)) ^ 2 * (1 + rmqK n) := by ring
    _ ≤ n / 2 + n / 2 := Nat.add_le_add hdiv hrem
    _ ≤ n := by omega

private theorem term4_o_n {K n : ℕ} (hn : rmqSmallThreshold ≤ n)
    (hLM : max 64 (2 ^ 20 * K ^ 2) ≤ Nat.log 2 n) (hL8 : (Nat.log 2 n) ^ 8 ≤ n) :
    4 * K * ((sparseLevels (rmqNumSuper n) * rmqNumSuper n) * rmqWidthN n) ≤ n := by
  have hL64 : 64 ≤ Nat.log 2 n := le_trans (le_max_left _ _) hLM
  have hLK : 2 ^ 20 * K ^ 2 ≤ Nat.log 2 n := le_trans (le_max_right _ _) hLM
  have hmS_div := rmqNumSuper_le_div_add_two hn
  have hmS_le_n : rmqNumSuper n ≤ n := by
    have hb2 := two_le_rmqB hn
    have hk64 := sixtyfour_le_rmqK hn
    have hbk : 128 ≤ rmqB n * rmqK n := by nlinarith
    have hdiv : n / (rmqB n * rmqK n) ≤ n / 128 := Nat.div_le_div_left hbk (by decide)
    unfold rmqSmallThreshold at hn; omega
  have hlev : sparseLevels (rmqNumSuper n) ≤ 2 * Nat.log 2 n := by
    have h1 : Nat.log 2 (rmqNumSuper n) ≤ Nat.log 2 n := Nat.log_mono_right hmS_le_n
    rw [sparseLevels_eq]; omega
  have hwn : rmqWidthN n ≤ 2 * Nat.log 2 n := by
    have := max_one_clog_le_log_succ n
    unfold rmqWidthN; omega
  have hprod : sparseLevels (rmqNumSuper n) * rmqWidthN n ≤ 4 * (Nat.log 2 n) ^ 2 := by
    calc sparseLevels (rmqNumSuper n) * rmqWidthN n
        ≤ (2 * Nat.log 2 n) * (2 * Nat.log 2 n) := Nat.mul_le_mul hlev hwn
      _ = 4 * (Nat.log 2 n) ^ 2 := by ring
  have h32K : 32 * K ≤ rmqB n := by
    have : 256 * K ≤ Nat.log 2 n := by nlinarith
    unfold rmqB; omega
  have hdiv_b : 16 * K * (Nat.log 2 n) ^ 2 * (n / (rmqB n * rmqK n)) ≤ n / 2 := by
    have h1 : 32 * K * (Nat.log 2 n) ^ 2 ≤ rmqB n * rmqK n := by
      unfold rmqK; exact Nat.mul_le_mul_right ((Nat.log 2 n) ^ 2) h32K
    have h2 : 32 * K * (Nat.log 2 n) ^ 2 * (n / (rmqB n * rmqK n)) ≤
        rmqB n * rmqK n * (n / (rmqB n * rmqK n)) := Nat.mul_le_mul_right _ h1
    have h3 : rmqB n * rmqK n * (n / (rmqB n * rmqK n)) ≤ n := Nat.mul_div_le n _
    have heq : 32 * K * (Nat.log 2 n) ^ 2 * (n / (rmqB n * rmqK n)) =
        2 * (16 * K * (Nat.log 2 n) ^ 2 * (n / (rmqB n * rmqK n))) := by ring
    omega
  have hrem_b : 32 * K * (Nat.log 2 n) ^ 2 ≤ n / 2 := by
    have h64K : 64 * K ≤ Nat.log 2 n := by nlinarith
    have h1 : 64 * K * (Nat.log 2 n) ^ 2 ≤ (Nat.log 2 n) ^ 3 := by
      calc 64 * K * (Nat.log 2 n) ^ 2 = (64 * K) * (Nat.log 2 n) ^ 2 := by ring
        _ ≤ Nat.log 2 n * (Nat.log 2 n) ^ 2 := Nat.mul_le_mul_right _ h64K
        _ = (Nat.log 2 n) ^ 3 := by ring
    have h2 : (Nat.log 2 n) ^ 3 ≤ (Nat.log 2 n) ^ 8 :=
      Nat.pow_le_pow_right (by omega) (by decide)
    have heq : 64 * K * (Nat.log 2 n) ^ 2 = 2 * (32 * K * (Nat.log 2 n) ^ 2) := by ring
    omega
  calc 4 * K * ((sparseLevels (rmqNumSuper n) * rmqNumSuper n) * rmqWidthN n)
      = 4 * K * (rmqNumSuper n * (sparseLevels (rmqNumSuper n) * rmqWidthN n)) := by ring
    _ ≤ 4 * K * ((n / (rmqB n * rmqK n) + 2) * (4 * (Nat.log 2 n) ^ 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hmS_div hprod)
    _ = 16 * K * (Nat.log 2 n) ^ 2 * (n / (rmqB n * rmqK n)) +
        32 * K * (Nat.log 2 n) ^ 2 := by ring
    _ ≤ n / 2 + n / 2 := Nat.add_le_add hdiv_b hrem_b
    _ ≤ n := by omega

/-- `rmqExtraBits n = o(n)` as `n → ∞` (`Asymptotics.IsLittleO`). -/
theorem rmqExtraBits_isLittleO :
    (fun n : ℕ ↦ (rmqExtraBits n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff_nat_mul_le]
  intro C
  let K := C + 1
  let M : ℕ := max 64 (2 ^ 20 * K ^ 2)
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ M, fun n hn ↦ ?_⟩
  rw [Real.norm_natCast, Real.norm_natCast]
  have hM64 : 64 ≤ M := le_max_left _ _
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos M) hn
  have hlarge : rmqSmallThreshold ≤ n := by
    have h256 : 256 ≤ 2 ^ M := calc
      256 = 2 ^ 8 := by decide
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
    unfold rmqSmallThreshold; omega
  have hnot_small : ¬ n < rmqSmallThreshold := Nat.not_lt.mpr hlarge
  have hLM : M ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hn
  have hpowL : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hL8 : (Nat.log 2 n) ^ 8 ≤ n := (pow8_le_two_pow (by omega)).trans hpowL
  have ht1 := term1_o_n (K := K) hLM hL8
  have ht2 := term2_o_n (K := K) hLM hpowL hL8
  have ht3 := term3_o_n (K := K) (by omega) hlarge hLM hL8
  have ht4 := term4_o_n (K := K) hlarge hLM hL8
  have hnat : C * rmqExtraBits n ≤ n := by
    unfold rmqExtraBits
    simp only [hnot_small, ↓reduceIte]
    have htot : 4 * K * (2 * rmqB n +
        (2 ^ (2 * rmqB n) * rmqB n * rmqB n) * rmqWidthB n +
        (rmqNumSuper n * (sparseLevels (rmqK n) * rmqK n)) * rmqWidthK n +
        (sparseLevels (rmqNumSuper n) * rmqNumSuper n) * rmqWidthN n) ≤ 4 * n := by
      linarith
    have hK_le : K * (2 * rmqB n +
        (2 ^ (2 * rmqB n) * rmqB n * rmqB n) * rmqWidthB n +
        (rmqNumSuper n * (sparseLevels (rmqK n) * rmqK n)) * rmqWidthK n +
        (sparseLevels (rmqNumSuper n) * rmqNumSuper n) * rmqWidthN n) ≤ n := by linarith
    exact (Nat.mul_le_mul_right _ (Nat.le_succ C)).trans hK_le
  exact_mod_cast hnat

/-- Consequence of `rmqExtraBits_isLittleO`: `rmqExtraBits n = O(n)` globally for all `n`. -/
theorem exists_rmqExtraBits_linear : ∃ C : ℕ, ∀ n : ℕ, rmqExtraBits n ≤ C * n := by
  have h1 := (Asymptotics.isLittleO_iff_nat_mul_le.mp rmqExtraBits_isLittleO) 1
  rw [Filter.eventually_atTop] at h1
  obtain ⟨N, hN⟩ := h1
  have hfin : ∀ M : ℕ, ∃ B : ℕ, ∀ n < M, rmqExtraBits n ≤ B := by
    intro M
    induction M with
    | zero => exact ⟨0, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
    | succ M ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max B (rmqExtraBits M), fun n hn ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
      · exact (hB n hlt).trans (le_max_left _ _)
      · exact le_max_right _ _
  obtain ⟨B, hB⟩ := hfin N
  refine ⟨B + 1, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [rmqExtraBits, rmqSmallThreshold]
  · by_cases hlt : n < N
    · calc rmqExtraBits n ≤ B := hB n hlt
        _ ≤ B + 1 := Nat.le_succ B
        _ = (B + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (B + 1) * n := Nat.mul_le_mul_left _ hn_pos
    · have hge : N ≤ n := Nat.le_of_not_lt hlt
      have hle := hN n hge
      rw [Real.norm_natCast, Real.norm_natCast, Nat.cast_one, one_mul] at hle
      have hnat : rmqExtraBits n ≤ n := by exact_mod_cast hle
      calc rmqExtraBits n ≤ n := hnat
        _ = 1 * n := (Nat.one_mul n).symm
        _ ≤ (B + 1) * n := Nat.mul_le_mul_right n (by omega)

end Params

/-! ### 2. The `2n + o(n)`-Bit RMQ Augmentation Bitstring -/

section BitAugmentation

variable {α : Type u} [LinearOrder α]

/-- Padded values of micro-block `m` of `A : Fin n → α` (out-of-bounds slots get `⊤`). -/
def microBlockVals {n : ℕ} (A : Fin n → α) (m : ℕ) : Fin (rmqB n) → WithTop α :=
  fun r ↦ if h : m * rmqB n + r.val < n then (A ⟨m * rmqB n + r.val, h⟩ : WithTop α) else ⊤

/-- Component 1: concatenated `2b`-bit Cartesian codes of all `mMicro` micro-blocks. -/
def rmqComp1 {n : ℕ} (A : Fin n → α) : List Bool :=
  (List.ofFn fun m : Fin (rmqNumMicro n) ↦ stackCodeBits (microBlockVals A m.val)).flatten

/-- Flat entries of `T_micro`: for `(code, l, r)`, the clamped leftmost argmin `< b`. -/
def rmqComp2Entries (n : ℕ) : List ℕ :=
  let b := rmqB n
  List.ofFn fun idx : Fin (2 ^ (2 * b) * b * b) ↦
    let code := idx.val / (b * b)
    let rem := idx.val % (b * b)
    decodeArgminClamped b code (rem / b) (rem % b)

/-- Component 2: serialized `T_micro` table. -/
def rmqComp2 (n : ℕ) : List Bool :=
  encodeTable (rmqWidthB n) (rmqComp2Entries n)

/-- Global argmin inside micro-block `m` (`m * b + decodeArgmin ... 0 (b - 1)`). -/
def microFullArgmin {n : ℕ} (A : Fin n → α) (m : ℕ) : ℕ :=
  m * rmqB n + decodeArgminClamped (rmqB n) (stackCodeNat (microBlockVals A m)) 0 (rmqB n - 1)

/-- For `n ≥ 256` and `m < rmqNumMicro n`, `microFullArgmin A m` lies in
`[m * b, min ((m + 1) * b - 1) (n - 1)]` and minimizes `A` on micro-block `m`. -/
theorem microFullArgmin_spec {n : ℕ} (A : Fin n → α) (hn : rmqSmallThreshold ≤ n)
    {m : ℕ} (hm : m < rmqNumMicro n) :
    let p := microFullArgmin A m
    m * rmqB n ≤ p ∧ p < (m + 1) * rmqB n ∧ p < n ∧
      ∀ (hp : p < n) (q : Fin n),
        m * rmqB n ≤ q.val → q.val < (m + 1) * rmqB n → A ⟨p, hp⟩ ≤ A q := by
  have hb2 := two_le_rmqB hn
  have hmb_lt : m * rmqB n < n := by
    by_contra hge
    have h1 : n ≤ m * rmqB n := Nat.le_of_not_lt hge
    have h2 : rmqNumMicro n < m + 1 := by
      unfold rmqNumMicro
      apply Nat.div_lt_of_lt_mul
      have hmul : rmqB n * (m + 1) = m * rmqB n + rmqB n := by ring
      omega
    omega
  have hdec := decodeArgminClamped_stackCodeNat (microBlockVals A m)
    (l := 0) (r := rmqB n - 1) (Nat.zero_le _) (by omega)
  have hloc_lt : decodeArgminClamped (rmqB n) (stackCodeNat (microBlockVals A m)) 0 (rmqB n - 1) <
      rmqB n := by omega
  have hmin0 : microBlockVals A m
      ⟨decodeArgminClamped (rmqB n) (stackCodeNat (microBlockVals A m)) 0 (rmqB n - 1), hloc_lt⟩ ≤
      microBlockVals A m ⟨0, by omega⟩ :=
    hdec.2.2 hloc_lt ⟨0, by omega⟩ (Nat.zero_le _) (by omega)
  have hp_lt_n : microFullArgmin A m < n := by
    by_contra hge
    have hge' : ¬ (m * rmqB n +
        decodeArgminClamped (rmqB n) (stackCodeNat (microBlockVals A m)) 0 (rmqB n - 1) < n) := hge
    have hL : microBlockVals A m
        ⟨decodeArgminClamped (rmqB n) (stackCodeNat (microBlockVals A m)) 0 (rmqB n - 1),
          hloc_lt⟩ = ⊤ := by
      simp only [microBlockVals, hge', ↓reduceDIte]
    have hR : microBlockVals A m ⟨0, by omega⟩ = (A ⟨m * rmqB n, hmb_lt⟩ : WithTop α) := by
      simp only [microBlockVals, Nat.add_zero, hmb_lt, ↓reduceDIte]
    rw [hL, hR] at hmin0
    exact not_lt_of_ge hmin0 (WithTop.coe_lt_top _)
  refine ⟨Nat.le_add_right _ _, ?_, hp_lt_n, fun hp q hq1 hq2 ↦ ?_⟩
  · unfold microFullArgmin
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · have hq_loc : q.val - m * rmqB n < rmqB n := by
      rw [Nat.add_mul, Nat.one_mul] at hq2; omega
    have hq_min := hdec.2.2 hloc_lt ⟨q.val - m * rmqB n, hq_loc⟩ (Nat.zero_le _) (by omega)
    have hq_eq : m * rmqB n + (q.val - m * rmqB n) = q.val := by omega
    have hL : microBlockVals A m
        ⟨decodeArgminClamped (rmqB n) (stackCodeNat (microBlockVals A m)) 0 (rmqB n - 1),
          hloc_lt⟩ = (A ⟨microFullArgmin A m, hp⟩ : WithTop α) := by
      change (if h : microFullArgmin A m < n then
        (A ⟨microFullArgmin A m, h⟩ : WithTop α) else ⊤) = _
      simp only [hp, ↓reduceDIte]
    have hR : microBlockVals A m ⟨q.val - m * rmqB n, hq_loc⟩ = (A q : WithTop α) := by
      simp only [microBlockVals, hq_eq, q.isLt, ↓reduceDIte]
    rw [hL, hR] at hq_min
    exact WithTop.coe_le_coe.mp hq_min

/-- Minimum value of each micro-block inside superblock `s` (padded with `⊤` past `mMicro`). -/
def superMicroVals {n : ℕ} (A : Fin n → α) (s : ℕ) : Fin (rmqK n) → WithTop α :=
  fun j ↦
    let m := s * rmqK n + j.val
    if hm : m < rmqNumMicro n ∧ microFullArgmin A m < n then
      (A ⟨microFullArgmin A m, hm.2⟩ : WithTop α)
    else ⊤

/-- Flat entries of all `mSuper` in-superblock sparse tables (Component 3). -/
def rmqComp3Entries {n : ℕ} (A : Fin n → α) : List ℕ :=
  let k := rmqK n
  let lv := sparseLevels k
  List.ofFn fun idx : Fin (rmqNumSuper n * (lv * k)) ↦
    let s := idx.val / (lv * k)
    let rem := idx.val % (lv * k)
    let t := rem / k
    let j := rem % k
    rangeArgmin (superMicroVals A s) j (min (j + 2 ^ t - 1) (k - 1))

/-- Component 3: serialized in-superblock sparse tables. -/
def rmqComp3 {n : ℕ} (A : Fin n → α) : List Bool :=
  encodeTable (rmqWidthK n) (rmqComp3Entries A)

/-- Global argmin of superblock `s` in `A`. -/
def superFullArgmin {n : ℕ} (A : Fin n → α) (s : ℕ) : ℕ :=
  let B := rmqB n * rmqK n
  rangeArgmin A (s * B) (min ((s + 1) * B - 1) (n - 1))

/-- For `n ≥ 256` and `s < rmqNumSuper n`, `superFullArgmin A s` lies in superblock `s`, is `< n`,
and minimizes `A` across superblock `s`. -/
theorem superFullArgmin_spec {n : ℕ} (A : Fin n → α) (hn : rmqSmallThreshold ≤ n)
    {s : ℕ} (hs : s < rmqNumSuper n) :
    let B := rmqB n * rmqK n
    let p := superFullArgmin A s
    s * B ≤ p ∧ p < (s + 1) * B ∧ p < n ∧
      ∀ (hp : p < n) (q : Fin n), s * B ≤ q.val → q.val < (s + 1) * B → A ⟨p, hp⟩ ≤ A q := by
  have hb2 := two_le_rmqB hn
  have hk64 := sixtyfour_le_rmqK hn
  have hB_pos : 0 < rmqB n * rmqK n := by positivity
  have hsk_lt : s * rmqK n < rmqNumMicro n := by
    by_contra hge
    have h1 : rmqNumMicro n ≤ s * rmqK n := Nat.le_of_not_lt hge
    have h2 : rmqNumSuper n < s + 1 := by
      unfold rmqNumSuper
      apply Nat.div_lt_of_lt_mul
      have hmul : rmqK n * (s + 1) = s * rmqK n + rmqK n := by ring
      omega
    omega
  have hsB_lt : s * (rmqB n * rmqK n) < n := by
    have h1 : s * (rmqB n * rmqK n) = (s * rmqK n) * rmqB n := by ring
    rw [h1]
    by_contra hge
    have h2 : n ≤ (s * rmqK n) * rmqB n := Nat.le_of_not_lt hge
    have h3 : rmqNumMicro n < s * rmqK n + 1 := by
      unfold rmqNumMicro
      apply Nat.div_lt_of_lt_mul
      have hmul : rmqB n * (s * rmqK n + 1) = (s * rmqK n) * rmqB n + rmqB n := by ring
      omega
    omega
  have hspec := rangeArgmin_spec A (l := s * (rmqB n * rmqK n))
    (r := min ((s + 1) * (rmqB n * rmqK n) - 1) (n - 1))
    (by
      have h1 : s * (rmqB n * rmqK n) + 1 ≤ (s + 1) * (rmqB n * rmqK n) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega)
    (by unfold rmqSmallThreshold at hn; omega)
  refine ⟨hspec.1, ?_, ?_, fun hp q hq1 hq2 ↦ hspec.2.2 hp q hq1 (by omega)⟩
  · have h1 : superFullArgmin A s ≤ (s + 1) * (rmqB n * rmqK n) - 1 :=
      hspec.2.1.trans (min_le_left _ _)
    have h2 : 1 ≤ (s + 1) * (rmqB n * rmqK n) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  · have h1 : superFullArgmin A s ≤ n - 1 := hspec.2.1.trans (min_le_right _ _)
    unfold rmqSmallThreshold at hn; omega

/-- Minimum value of each superblock `s < rmqNumSuper n` (padded with `⊤` if out of bounds). -/
def superBlockVals {n : ℕ} (A : Fin n → α) : Fin (rmqNumSuper n) → WithTop α :=
  fun s ↦
    if h : superFullArgmin A s.val < n then (A ⟨superFullArgmin A s.val, h⟩ : WithTop α) else ⊤

/-- Flat entries of the top-level sparse table (Component 4), storing global indices `< n`. -/
def rmqComp4Entries {n : ℕ} (A : Fin n → α) : List ℕ :=
  (sparseTableEntries (superBlockVals A)).map fun sIdx ↦ superFullArgmin A sIdx

/-- Component 4: serialized top-level sparse table. -/
def rmqComp4 {n : ℕ} (A : Fin n → α) : List Bool :=
  encodeTable (rmqWidthN n) (rmqComp4Entries A)

/-- Direct `n × n` argmin table for small arrays `n < 256`. -/
def rmqSmallEntries {n : ℕ} (A : Fin n → α) : List ℕ :=
  List.ofFn fun idx : Fin (n * n) ↦ rangeArgmin A (idx.val / n) (idx.val % n)

/-- Full flat bitstring augmentation for `A : Fin n → α` occupying `≤ 2n + rmqExtraBits n` bits. -/
def rmqAugBits {n : ℕ} (A : Fin n → α) : List Bool :=
  if n < rmqSmallThreshold then
    encodeTable (rmqWidthN n) (rmqSmallEntries A)
  else
    rmqComp1 A ++ rmqComp2 n ++ rmqComp3 A ++ rmqComp4 A

/-- Exact bit length of `rmqComp1 A`. -/
theorem length_rmqComp1 {n : ℕ} (A : Fin n → α) :
    (rmqComp1 A).length = rmqNumMicro n * (2 * rmqB n) := by
  unfold rmqComp1
  rw [length_flatten_eq_mul (2 * rmqB n)]
  · simp
  · intro blk hblk
    rw [List.mem_ofFn] at hblk
    obtain ⟨m, rfl⟩ := hblk
    exact length_stackCodeBits _

/-- Exact bit length of `rmqComp2 n`. -/
theorem length_rmqComp2 (n : ℕ) :
    (rmqComp2 n).length = (2 ^ (2 * rmqB n) * rmqB n * rmqB n) * rmqWidthB n := by
  simp [rmqComp2, rmqComp2Entries]

/-- Exact bit length of `rmqComp3 A`. -/
theorem length_rmqComp3 {n : ℕ} (A : Fin n → α) :
    (rmqComp3 A).length =
      (rmqNumSuper n * (sparseLevels (rmqK n) * rmqK n)) * rmqWidthK n := by
  simp [rmqComp3, rmqComp3Entries]

/-- Exact bit length of `rmqComp4 A`. -/
theorem length_rmqComp4 {n : ℕ} (A : Fin n → α) :
    (rmqComp4 A).length =
      (sparseLevels (rmqNumSuper n) * rmqNumSuper n) * rmqWidthN n := by
  simp [rmqComp4, rmqComp4Entries]

/-- **Space bound for Lemma 5 (`main.tex:324`)**:
`(rmqAugBits A).length ≤ 2 * n + rmqExtraBits n`. -/
theorem length_rmqAugBits_le {n : ℕ} (A : Fin n → α) :
    (rmqAugBits A).length ≤ 2 * n + rmqExtraBits n := by
  unfold rmqAugBits rmqExtraBits
  split_ifs with hsmall
  · simp only [length_encodeTable, rmqSmallEntries, List.length_ofFn]
    omega
  · have hlarge : rmqSmallThreshold ≤ n := Nat.le_of_not_lt hsmall
    have hcomp1 : rmqNumMicro n * (2 * rmqB n) ≤ 2 * n + 2 * rmqB n := by
      have hm := rmqNumMicro_le_div_succ hlarge
      have hmul := Nat.mul_le_mul_right (2 * rmqB n) hm
      have hdiv_le : n / rmqB n * rmqB n ≤ n := Nat.div_mul_le_self n (rmqB n)
      calc rmqNumMicro n * (2 * rmqB n)
          ≤ (n / rmqB n + 1) * (2 * rmqB n) := hmul
        _ = 2 * (n / rmqB n * rmqB n) + 2 * rmqB n := by ring
        _ ≤ 2 * n + 2 * rmqB n := by omega
    simp only [List.length_append, length_rmqComp1, length_rmqComp2, length_rmqComp3,
      length_rmqComp4]
    omega

/-- For `n ≥ 256` and `j < n`, its micro-block index `j / rmqB n` is `< rmqNumMicro n`. -/
theorem div_lt_rmqNumMicro {n j : ℕ} (hn : rmqSmallThreshold ≤ n) (hj : j < n) :
    j / rmqB n < rmqNumMicro n := by
  have hb2 := two_le_rmqB hn
  unfold rmqNumMicro
  have h1 : (j / rmqB n + 1) * rmqB n ≤ n + rmqB n - 1 := by
    have := Nat.div_mul_le_self j (rmqB n)
    rw [Nat.add_mul, Nat.one_mul]; omega
  exact (Nat.le_div_iff_mul_le (by omega)).mpr h1

/-- For `n ≥ 256` and `m < rmqNumMicro n`, its superblock index `m / rmqK n` is
`< rmqNumSuper n`. -/
theorem div_lt_rmqNumSuper {n m : ℕ} (hn : rmqSmallThreshold ≤ n) (hm : m < rmqNumMicro n) :
    m / rmqK n < rmqNumSuper n := by
  have hk64 := sixtyfour_le_rmqK hn
  unfold rmqNumSuper
  have h1 : (m / rmqK n + 1) * rmqK n ≤ rmqNumMicro n + rmqK n - 1 := by
    have := Nat.div_mul_le_self m (rmqK n)
    rw [Nat.add_mul, Nat.one_mul]; omega
  exact (Nat.le_div_iff_mul_le (by omega)).mpr h1

/-- Semantic bit-read for small arrays (`n < 256`): recovers `rangeArgmin A i j`. -/
theorem readBitsFrom_rmqAugBits_small {n i j : ℕ} (A : Fin n → α)
    (hsmall : n < rmqSmallThreshold) (hij : i ≤ j) (hj : j < n) :
    readBitsFrom (rmqAugBits A) ((i * n + j) * rmqWidthN n) (rmqWidthN n) =
      rangeArgmin A i j := by
  have haug : rmqAugBits A = encodeTable (rmqWidthN n) (rmqSmallEntries A) := by
    unfold rmqAugBits; simp only [hsmall, ↓reduceIte]
  have hidx_lt : i * n + j < (rmqSmallEntries A).length := by
    simp only [rmqSmallEntries, List.length_ofFn]
    have hi1 : i + 1 ≤ n := by omega
    calc i * n + j < i * n + n := Nat.add_lt_add_left hj _
      _ = (i + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ n * n := Nat.mul_le_mul_right n hi1
  have hentry : (rmqSmallEntries A)[i * n + j]'hidx_lt = rangeArgmin A i j := by
    simp only [rmqSmallEntries, List.getElem_ofFn]
    have hdiv : (i * n + j) / n = i := by
      rw [Nat.mul_comm i n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod : (i * n + j) % n = j := by
      rw [Nat.mul_comm i n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    rw [hdiv, hmod]
  have hsp := rangeArgmin_spec A hij hj
  have hfit : (rmqSmallEntries A)[i * n + j]'hidx_lt < 2 ^ rmqWidthN n := by
    rw [hentry]
    exact lt_two_pow_width (by omega)
  rw [haug, ← hentry]
  simpa only [List.nil_append, List.append_nil, List.length_nil, zero_add] using
    readBitsFrom_table [] [] (rmqWidthN n) (rmqSmallEntries A) hidx_lt hfit

/-- Semantic bit-read for Component 1: recovers `stackCodeNat (microBlockVals A m)`. -/
theorem readBitsFrom_rmqAugBits_comp1 {n m : ℕ} (A : Fin n → α)
    (hn : rmqSmallThreshold ≤ n) (hm : m < rmqNumMicro n) :
    readBitsFrom (rmqAugBits A) (m * (2 * rmqB n)) (2 * rmqB n) =
      stackCodeNat (microBlockVals A m) := by
  have hnot_small : ¬ n < rmqSmallThreshold := Nat.not_lt.mpr hn
  have haug : rmqAugBits A = rmqComp1 A ++ rmqComp2 n ++ rmqComp3 A ++ rmqComp4 A := by
    unfold rmqAugBits; simp only [hnot_small, ↓reduceIte]
  rw [haug, List.append_assoc, List.append_assoc]
  have hblocks := readBitsFrom_blocks [] (rmqComp2 n ++ (rmqComp3 A ++ rmqComp4 A)) (2 * rmqB n)
    (List.ofFn fun idx : Fin (rmqNumMicro n) ↦ stackCodeBits (microBlockVals A idx.val))
    (fun blk hblk ↦ by
      rw [List.mem_ofFn] at hblk; obtain ⟨idx, rfl⟩ := hblk; exact length_stackCodeBits _)
    (by simpa using hm)
  simpa only [List.nil_append, List.length_nil, zero_add, List.getElem_ofFn, rmqComp1,
    decodeNatBits_stackCodeBits] using hblocks

/-- Semantic bit-read for Component 2 (`T_micro`): recovers `decodeArgminClamped b code l r`. -/
theorem readBitsFrom_rmqAugBits_comp2 {n code l r : ℕ} (A : Fin n → α)
    (hn : rmqSmallThreshold ≤ n) (hcode : code < 2 ^ (2 * rmqB n))
    (hl : l < rmqB n) (hr : r < rmqB n) :
    readBitsFrom (rmqAugBits A)
      (rmqOff2 n + (code * (rmqB n * rmqB n) + l * rmqB n + r) * rmqWidthB n) (rmqWidthB n) =
      decodeArgminClamped (rmqB n) code l r := by
  have hnot_small : ¬ n < rmqSmallThreshold := Nat.not_lt.mpr hn
  have hb2 := two_le_rmqB hn
  have haug : rmqAugBits A = rmqComp1 A ++ rmqComp2 n ++ rmqComp3 A ++ rmqComp4 A := by
    unfold rmqAugBits; simp only [hnot_small, ↓reduceIte]
  have hlr_lt : l * rmqB n + r < rmqB n * rmqB n := by
    have hl1 : l + 1 ≤ rmqB n := hl
    calc l * rmqB n + r < l * rmqB n + rmqB n := Nat.add_lt_add_left hr _
      _ = (l + 1) * rmqB n := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ rmqB n * rmqB n := Nat.mul_le_mul_right (rmqB n) hl1
  have hidx_lt : code * (rmqB n * rmqB n) + l * rmqB n + r < (rmqComp2Entries n).length := by
    simp only [rmqComp2Entries, List.length_ofFn]
    have h2 : code + 1 ≤ 2 ^ (2 * rmqB n) := hcode
    calc code * (rmqB n * rmqB n) + l * rmqB n + r
        < code * (rmqB n * rmqB n) + rmqB n * rmqB n := by omega
      _ = (code + 1) * (rmqB n * rmqB n) := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (2 * rmqB n) * (rmqB n * rmqB n) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (2 * rmqB n) * rmqB n * rmqB n := by ring
  have hentry : (rmqComp2Entries n)[code * (rmqB n * rmqB n) + l * rmqB n + r]'hidx_lt =
      decodeArgminClamped (rmqB n) code l r := by
    simp only [rmqComp2Entries, List.getElem_ofFn]
    have hbb_pos : 0 < rmqB n * rmqB n := by nlinarith
    have hdiv1 : (code * (rmqB n * rmqB n) + (l * rmqB n + r)) / (rmqB n * rmqB n) = code := by
      rw [Nat.mul_comm code _, Nat.mul_add_div hbb_pos, Nat.div_eq_of_lt hlr_lt, Nat.add_zero]
    have hmod1 : (code * (rmqB n * rmqB n) + (l * rmqB n + r)) % (rmqB n * rmqB n) =
        l * rmqB n + r := by
      rw [Nat.mul_comm code _, Nat.mul_add_mod, Nat.mod_eq_of_lt hlr_lt]
    have hdiv2 : (l * rmqB n + r) / rmqB n = l := by
      rw [Nat.mul_comm l _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
    have hmod2 : (l * rmqB n + r) % rmqB n = r := by
      rw [Nat.mul_comm l _, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hassoc : code * (rmqB n * rmqB n) + l * rmqB n + r =
        code * (rmqB n * rmqB n) + (l * rmqB n + r) := by omega
    rw [hassoc, hdiv1, hmod1, hdiv2, hmod2]
  have hfit :
      (rmqComp2Entries n)[code * (rmqB n * rmqB n) + l * rmqB n + r]'hidx_lt <
        2 ^ rmqWidthB n := by
    rw [hentry]
    exact lt_two_pow_width (lt_of_le_of_lt (decodeArgminClamped_le (rmqB n) code l r) hr)
  rw [haug, List.append_assoc (rmqComp1 A ++ rmqComp2 n)]
  have htbl := readBitsFrom_table (rmqComp1 A) (rmqComp3 A ++ rmqComp4 A) (rmqWidthB n)
    (rmqComp2Entries n) hidx_lt hfit
  rw [length_rmqComp1, ← rmqOff2] at htbl
  rw [← hentry]
  exact htbl

/-- Semantic spec for the decoded argmin of any in-bounds subrange `[l, r]` of micro-block `m`. -/
theorem microRangeArgmin_spec {n m l r : ℕ} (A : Fin n → α)
    (hlr : l ≤ r) (hr : r < rmqB n) (hstart : m * rmqB n + l < n) :
    let p := m * rmqB n + decodeArgminClamped (rmqB n) (stackCodeNat (microBlockVals A m)) l r
    m * rmqB n + l ≤ p ∧ p ≤ m * rmqB n + r ∧ p < n ∧
      ∀ (hp : p < n) (q : Fin n),
        m * rmqB n + l ≤ q.val → q.val ≤ m * rmqB n + r → A ⟨p, hp⟩ ≤ A q := by
  have hdec := decodeArgminClamped_stackCodeNat (microBlockVals A m) hlr hr
  set loc := decodeArgminClamped (rmqB n) (stackCodeNat (microBlockVals A m)) l r
  have hloc_lt : loc < rmqB n := by omega
  have hminl : microBlockVals A m ⟨loc, hloc_lt⟩ ≤
      microBlockVals A m ⟨l, lt_of_le_of_lt hlr hr⟩ :=
    hdec.2.2 hloc_lt ⟨l, lt_of_le_of_lt hlr hr⟩ le_rfl hlr
  have hl_eq : microBlockVals A m ⟨l, lt_of_le_of_lt hlr hr⟩ =
      (A ⟨m * rmqB n + l, hstart⟩ : WithTop α) := by
    simp only [microBlockVals, hstart, ↓reduceDIte]
  have hp_lt_n : m * rmqB n + loc < n := by
    by_contra hge
    have hL : microBlockVals A m ⟨loc, hloc_lt⟩ = ⊤ := by
      simp only [microBlockVals, hge, ↓reduceDIte]
    rw [hL, hl_eq] at hminl
    exact not_lt_of_ge hminl (WithTop.coe_lt_top _)
  refine ⟨by omega, by omega, hp_lt_n, fun hp q hq1 hq2 ↦ ?_⟩
  have hqloc_lt : q.val - m * rmqB n < rmqB n := by omega
  have hqmin := hdec.2.2 hloc_lt ⟨q.val - m * rmqB n, hqloc_lt⟩ (by dsimp; omega) (by dsimp; omega)
  have hqeq : m * rmqB n + (q.val - m * rmqB n) = q.val := by omega
  have hL : microBlockVals A m ⟨loc, hloc_lt⟩ = (A ⟨m * rmqB n + loc, hp⟩ : WithTop α) := by
    simp only [microBlockVals, hp, ↓reduceDIte]
  have hR : microBlockVals A m ⟨q.val - m * rmqB n, hqloc_lt⟩ = (A q : WithTop α) := by
    simp only [microBlockVals, hqeq, q.isLt, ↓reduceDIte]
  rw [hL, hR] at hqmin
  exact WithTop.coe_le_coe.mp hqmin

/-- Full-block decoded index agrees with `microFullArgmin A m`. -/
theorem microFullArgmin_eq_decoded {n m : ℕ} (A : Fin n → α) :
    m * rmqB n + decodeArgminClamped (rmqB n) (stackCodeNat (microBlockVals A m)) 0 (rmqB n - 1) =
      microFullArgmin A m := by
  simp [microFullArgmin]

/-- Semantic value of `superMicroVals A s` at an in-bounds micro-block `s * k + j`. -/
theorem superMicroVals_eq {n s : ℕ} (A : Fin n → α) {j : Fin (rmqK n)}
    (hm : s * rmqK n + j.val < rmqNumMicro n) (hp : microFullArgmin A (s * rmqK n + j.val) < n) :
    superMicroVals A s j = (A ⟨microFullArgmin A (s * rmqK n + j.val), hp⟩ : WithTop α) := by
  unfold superMicroVals
  simp only [hm, hp, and_self, ↓reduceDIte]

/-- Semantic bit-read for Component 3 (in-superblock sparse tables). -/
theorem readBitsFrom_rmqAugBits_comp3 {n s t j : ℕ} (A : Fin n → α)
    (hn : rmqSmallThreshold ≤ n) (hs : s < rmqNumSuper n)
    (ht : t < sparseLevels (rmqK n)) (hj : j < rmqK n) :
    readBitsFrom (rmqAugBits A)
      (rmqOff3 n + (s * (sparseLevels (rmqK n) * rmqK n) + t * rmqK n + j) * rmqWidthK n)
      (rmqWidthK n) =
      rangeArgmin (superMicroVals A s) j (min (j + 2 ^ t - 1) (rmqK n - 1)) := by
  have hnot_small : ¬ n < rmqSmallThreshold := Nat.not_lt.mpr hn
  have hk64 := sixtyfour_le_rmqK hn
  set k := rmqK n
  set lv := sparseLevels k
  have haug : rmqAugBits A = rmqComp1 A ++ rmqComp2 n ++ rmqComp3 A ++ rmqComp4 A := by
    unfold rmqAugBits; simp only [hnot_small, ↓reduceIte]
  have htk_lt : t * k + j < lv * k := by
    have ht1 : t + 1 ≤ lv := ht
    calc t * k + j < t * k + k := Nat.add_lt_add_left hj _
      _ = (t + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ lv * k := Nat.mul_le_mul_right k ht1
  have hidx_lt : s * (lv * k) + t * k + j < (rmqComp3Entries A).length := by
    simp only [rmqComp3Entries, List.length_ofFn]
    have hs1 : s + 1 ≤ rmqNumSuper n := hs
    calc s * (lv * k) + t * k + j < s * (lv * k) + lv * k := by omega
      _ = (s + 1) * (lv * k) := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ rmqNumSuper n * (lv * k) := Nat.mul_le_mul_right (lv * k) hs1
  have hentry : (rmqComp3Entries A)[s * (lv * k) + t * k + j]'hidx_lt =
      rangeArgmin (superMicroVals A s) j (min (j + 2 ^ t - 1) (k - 1)) := by
    simp only [rmqComp3Entries, List.getElem_ofFn]
    have hlvk_pos : 0 < lv * k := by
      have : 0 < lv := by
        dsimp only [lv]
        rw [sparseLevels_eq]; omega
      nlinarith
    have hassoc : s * (lv * k) + t * k + j = s * (lv * k) + (t * k + j) := by omega
    have hdiv1 : (s * (lv * k) + (t * k + j)) / (lv * k) = s := by
      rw [Nat.mul_comm s (lv * k), Nat.mul_add_div hlvk_pos, Nat.div_eq_of_lt htk_lt, Nat.add_zero]
    have hmod1 : (s * (lv * k) + (t * k + j)) % (lv * k) = t * k + j := by
      rw [Nat.mul_comm s (lv * k), Nat.mul_add_mod, Nat.mod_eq_of_lt htk_lt]
    have hdiv2 : (t * k + j) / k = t := by
      rw [Nat.mul_comm t k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod2 : (t * k + j) % k = j := by
      rw [Nat.mul_comm t k, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    rw [hassoc, hdiv1, hmod1, hdiv2, hmod2]
  have hr_spec := rangeArgmin_spec (superMicroVals A s) (l := j) (r := min (j + 2 ^ t - 1) (k - 1))
    (by have := Nat.two_pow_pos t; omega) (by omega)
  have hfit : (rmqComp3Entries A)[s * (lv * k) + t * k + j]'hidx_lt < 2 ^ rmqWidthK n := by
    rw [hentry]
    exact lt_two_pow_width (by omega)
  rw [haug]
  have htbl := readBitsFrom_table (rmqComp1 A ++ rmqComp2 n) (rmqComp4 A) (rmqWidthK n)
    (rmqComp3Entries A) hidx_lt hfit
  have hoff : (rmqComp1 A ++ rmqComp2 n).length = rmqOff3 n := by
    simp [length_rmqComp1, length_rmqComp2, rmqOff3, rmqOff2]
  rw [hoff] at htbl
  rw [← hentry]
  exact htbl

/-- Semantic value of `superBlockVals A` at a valid superblock `s`. -/
theorem superBlockVals_eq {n : ℕ} (A : Fin n → α) {s : Fin (rmqNumSuper n)}
    (hp : superFullArgmin A s.val < n) :
    superBlockVals A s = (A ⟨superFullArgmin A s.val, hp⟩ : WithTop α) := by
  unfold superBlockVals
  simp only [hp, ↓reduceDIte]

/-- Semantic bit-read for Component 4 (top-level sparse table). -/
theorem readBitsFrom_rmqAugBits_comp4 {n t s : ℕ} (A : Fin n → α)
    (hn : rmqSmallThreshold ≤ n) (ht : t < sparseLevels (rmqNumSuper n)) (hs : s < rmqNumSuper n) :
    readBitsFrom (rmqAugBits A) (rmqOff4 n + (t * rmqNumSuper n + s) * rmqWidthN n) (rmqWidthN n) =
      superFullArgmin A
        (rangeArgmin (superBlockVals A) s (min (s + 2 ^ t - 1) (rmqNumSuper n - 1))) := by
  have hnot_small : ¬ n < rmqSmallThreshold := Nat.not_lt.mpr hn
  set mS := rmqNumSuper n
  have haug : rmqAugBits A = rmqComp1 A ++ rmqComp2 n ++ rmqComp3 A ++ rmqComp4 A := by
    unfold rmqAugBits; simp only [hnot_small, ↓reduceIte]
  have hidx_st : t * mS + s < (sparseTableEntries (superBlockVals A)).length := by
    rw [length_sparseTableEntries]
    have ht1 : t + 1 ≤ sparseLevels mS := ht
    calc t * mS + s < t * mS + mS := Nat.add_lt_add_left hs _
      _ = (t + 1) * mS := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ sparseLevels mS * mS := Nat.mul_le_mul_right mS ht1
  have hidx_lt : t * mS + s < (rmqComp4Entries A).length := by
    simpa only [rmqComp4Entries, List.length_map] using hidx_st
  have hentry : (rmqComp4Entries A)[t * mS + s]'hidx_lt =
      superFullArgmin A (rangeArgmin (superBlockVals A) s (min (s + 2 ^ t - 1) (mS - 1))) := by
    simp only [rmqComp4Entries, List.getElem_map]
    rw [getElem_sparseTableEntries (superBlockVals A) ht hs]
  have hsIdx_lt : rangeArgmin (superBlockVals A) s (min (s + 2 ^ t - 1) (mS - 1)) < mS := by
    have hsp := rangeArgmin_spec (superBlockVals A) (l := s) (r := min (s + 2 ^ t - 1) (mS - 1))
      (by have := Nat.two_pow_pos t; omega) (by omega)
    omega
  have hfit : (rmqComp4Entries A)[t * mS + s]'hidx_lt < 2 ^ rmqWidthN n := by
    rw [hentry]
    exact lt_two_pow_width (superFullArgmin_spec A hn hsIdx_lt).2.2.1
  rw [haug]
  have htbl := readBitsFrom_table (rmqComp1 A ++ rmqComp2 n ++ rmqComp3 A) [] (rmqWidthN n)
    (rmqComp4Entries A) hidx_lt hfit
  have hoff : (rmqComp1 A ++ rmqComp2 n ++ rmqComp3 A).length = rmqOff4 n := by
    simp [length_rmqComp1, length_rmqComp2, length_rmqComp3, rmqOff4, rmqOff3, rmqOff2,
      Nat.add_assoc]
  rw [hoff, List.append_nil] at htbl
  rw [← hentry]
  exact htbl

end BitAugmentation

end Papers.arxiv_2301_05338
