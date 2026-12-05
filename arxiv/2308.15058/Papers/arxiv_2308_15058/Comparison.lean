module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aljoscha Meyer, "Better Prefix
   Authentication", arXiv:2308.15058, https://arxiv.org/abs/2308.15058. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2308_15058.CertificateSize
public import Papers.arxiv_2308_15058.LinkingScheme

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Comparisons, Base-3 Optimality, Table 1, and Ternary Trees

This module formalizes the quantitative comparisons and optimality results of Sections 5 and 6 of
Aljoscha Meyer, *Better Prefix Authentication* (`arXiv:2308.15058`, `main.tex:639-694`):

* Exact asymptotic ratio `(3 * log_3 x) / (2 * log_2 x) = log 8 / log 9 ∈ (0.9463, 0.9465)`
  (`main.tex:639`).
* Counterexample and sharp threshold repairs for the comparison `3 ⌈log_3 n⌉` vs `2 ⌈log_2 n⌉`
  (`main.tex:639`): the literal strict inequality for `n > 2^16` fails at `n ∈ {2^18, 2^21, 2^24,
  2^27}` (equalities also visible in Table 1), while `≤` holds for all `n > 2^16` (sharp at `2^16`)
  and `<` holds for all `n > 2^27` (sharp at `2^27`).
* Verification of all 54 rows of Table 1 (`fig_sizes`, `main.tex:647-673`).
* Proof that base `b = 3` uniquely minimizes `b / log b` among all integers `b ≥ 2`, with
  asymptotic limit `(b * ⌈log_b n⌉) / log n → b / log b` and eventual strict dominance of `SLLS_3`
  over every `SLLS_b` (`b ≠ 3`, `main.tex:681`).
* Complete ternary tree inefficiency (`main.tex:687-694`, Fig. 13): two root-to-leaf-parent paths
  diverging at the root of a depth-`d` ternary tree have out-neighborhood cardinality `4 * d - 1`.

## Main definitions

* `table1Entries`: the 54 boundary entries of Table 1 (`main.tex:647-673`).
* `TernaryNode`, `ternaryTreeDigraph`, `ternaryTreeOut`, `ternaryTwoPathPool`: complete ternary
  tree of depth `d` and the union of two root-to-leaf-parent paths (`main.tex:692`).

## Main results

* `ratio_slls3_slls2`, `ratio_slls3_slls2_bounds`: exact ratio `log 8 / log 9 ≈ 0.9464`
  (`main.tex:639`).
* `not_slls3_lt_slls2_of_gt_pow_16`, `slls3_le_slls2_of_gt_pow_16`, `slls2_lt_slls3_at_pow_16`,
  `slls3_lt_slls2_of_gt_pow_27`, `slls3_eq_slls2_at_pow_27`: counterexample and sharp repairs for
  `main.tex:639`.
* `table1_entries_verified`: exact verification of all 54 rows of Table 1 (`main.tex:647-673`).
* `three_div_log_three_lt`, `two_div_log_two_eq_four`, `two_div_log_two_lt_of_ge_five`,
  `tendsto_sllsb_div_log`, `slls3_eventually_lt_sllsb`: optimality of base `3` (`main.tex:681`).
* `ternaryTwoPathPool_out_card`: exact `4 * d - 1` out-neighborhood size (`main.tex:692`).
-/

public section

namespace Papers.arxiv_2308_15058

/-! ### Asymptotic ratio `SLLS_3 / SLLS_2` (`main.tex:639`) -/

/-- Exact ratio `(3 * log_3 x) / (2 * log_2 x) = log 8 / log 9` for all `x > 1` (`main.tex:639`). -/
theorem ratio_slls3_slls2 {x : ℝ} (hx : 1 < x) :
    (3 * Real.logb 3 x) / (2 * Real.logb 2 x) = Real.log 8 / Real.log 9 := by
  have hlogx : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlog3 : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [Real.logb, Real.logb, hlog8, hlog9]
  field_simp

/-- Numerical bounds `0.9463 < log 8 / log 9 < 0.9465` confirming `≈ 0.9464` (`main.tex:639`). -/
theorem ratio_slls3_slls2_bounds :
    (9463 : ℝ) / 10000 < Real.log 8 / Real.log 9 ∧
      Real.log 8 / Real.log 9 < (9465 : ℝ) / 10000 := by
  have hlog9_pos : 0 < Real.log 9 := Real.log_pos (by norm_num)
  constructor
  · have hpow : (9 : ℝ) ^ (194 : ℕ) < (8 : ℝ) ^ (205 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have h1 : (194 : ℝ) / 205 < Real.log 8 / Real.log 9 := by
      rw [div_lt_div_iff₀ (by norm_num) hlog9_pos]
      linarith
    linarith
  · have hpow : (8 : ℝ) ^ (56 : ℕ) < (9 : ℝ) ^ (53 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have h1 : Real.log 8 / Real.log 9 < (53 : ℝ) / 56 := by
      rw [div_lt_div_iff₀ hlog9_pos (by norm_num)]
      linarith
    linarith

/-! ### Exact threshold comparison `3 ⌈log_3 n⌉` vs `2 ⌈log_2 n⌉` (`main.tex:639`) -/

private theorem clog_eq_of_pow_lt_le {b n k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hlo : b ^ (k - 1) < n) (hhi : n ≤ b ^ k) : Nat.clog b n = k := by
  apply le_antisymm
  · exact Nat.clog_le_of_le_pow hhi
  · by_contra hnot
    have hle : Nat.clog b n ≤ k - 1 := by omega
    have := le_trans (Nat.le_pow_clog (by omega : 1 < b) n) (Nat.pow_le_pow_right (by omega) hle)
    omega

/-- Equality at `n = 2 ^ 18`: `3 ⌈log_3 (2^18)⌉ = 36 = 2 ⌈log_2 (2^18)⌉`
(Table 1, `main.tex:649`). -/
theorem slls3_eq_slls2_at_pow_18 :
    3 * Nat.clog 3 (2 ^ 18) = 2 * Nat.clog 2 (2 ^ 18) := by
  rw [Nat.clog_pow 2 18 (by omega),
    clog_eq_of_pow_lt_le (b := 3) (k := 12) (by omega) (by omega) (by norm_num) (by norm_num)]

/-- Equality at `n = 2 ^ 21`: `3 ⌈log_3 (2^21)⌉ = 42 = 2 ⌈log_2 (2^21)⌉`
(Table 1, `main.tex:654`). -/
theorem slls3_eq_slls2_at_pow_21 :
    3 * Nat.clog 3 (2 ^ 21) = 2 * Nat.clog 2 (2 ^ 21) := by
  rw [Nat.clog_pow 2 21 (by omega),
    clog_eq_of_pow_lt_le (b := 3) (k := 14) (by omega) (by omega) (by norm_num) (by norm_num)]

/-- Equality at `n = 2 ^ 24`: `3 ⌈log_3 (2^24)⌉ = 48 = 2 ⌈log_2 (2^24)⌉`
(Table 1, `main.tex:659`). -/
theorem slls3_eq_slls2_at_pow_24 :
    3 * Nat.clog 3 (2 ^ 24) = 2 * Nat.clog 2 (2 ^ 24) := by
  rw [Nat.clog_pow 2 24 (by omega),
    clog_eq_of_pow_lt_le (b := 3) (k := 16) (by omega) (by omega) (by norm_num) (by norm_num)]

/-- Equality at `n = 2 ^ 27`: `3 ⌈log_3 (2^27)⌉ = 54 = 2 ⌈log_2 (2^27)⌉`
(Table 1, `main.tex:664`). -/
theorem slls3_eq_slls2_at_pow_27 :
    3 * Nat.clog 3 (2 ^ 27) = 2 * Nat.clog 2 (2 ^ 27) := by
  rw [Nat.clog_pow 2 27 (by omega),
    clog_eq_of_pow_lt_le (b := 3) (k := 18) (by omega) (by omega) (by norm_num) (by norm_num)]

/-- Counterexample to the literal strict-inequality claim of `main.tex:639`
(*"For all `n > 2^16`, `3 ⌈log_3 n⌉` is strictly less than `2 ⌈log_2 n⌉`"*): fails at `n = 2^18`
(and also at `2^21, 2^24, 2^27`). -/
theorem not_slls3_lt_slls2_of_gt_pow_16 :
    ¬ ∀ n : ℕ, 2 ^ 16 < n → 3 * Nat.clog 3 n < 2 * Nat.clog 2 n := by
  intro h
  have h18 := h (2 ^ 18) (by norm_num)
  have heq := slls3_eq_slls2_at_pow_18
  omega

private theorem two_mul_eight_pow_le_nine_pow {q : ℕ} (hq : 6 ≤ q) :
    2 * 8 ^ q ≤ 9 ^ q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  clear hq
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ, pow_succ]
    omega

private theorem four_mul_eight_pow_le_three_mul_nine_pow {q : ℕ} (hq : 3 ≤ q) :
    4 * 8 ^ q ≤ 3 * 9 ^ q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  clear hq
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ, pow_succ]
    omega

private theorem three_mul_eight_pow_le_nine_pow {q : ℕ} (hq : 10 ≤ q) :
    3 * 8 ^ q ≤ 9 ^ q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  clear hq
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ, pow_succ]
    omega

/-- Sharp non-strict repair of `main.tex:639`: for all `n > 2 ^ 16`,
`3 * Nat.clog 3 n ≤ 2 * Nat.clog 2 n`. -/
theorem slls3_le_slls2_of_gt_pow_16 {n : ℕ} (hn : 2 ^ 16 < n) :
    3 * Nat.clog 3 n ≤ 2 * Nat.clog 2 n := by
  let k := Nat.clog 2 n
  have hk17 : 17 ≤ k := by
    by_contra hnot
    have hle : k ≤ 16 := by omega
    have := le_trans (Nat.le_pow_clog (by omega : 1 < 2) n) (Nat.pow_le_pow_right (by omega) hle)
    omega
  have hn_le : n ≤ 2 ^ k := Nat.le_pow_clog (by omega : 1 < 2) n
  let q := k / 3
  let r := k % 3
  have hk_eq : k = 3 * q + r := (Nat.div_add_mod k 3).symm
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have h8 : 2 ^ (3 * q) = 8 ^ q := by rw [pow_mul]; norm_num
  have h9 : 3 ^ (2 * q) = 9 ^ q := by rw [pow_mul]; norm_num
  rcases hr with hr0 | hr1 | hr2
  · have hpow : 2 ^ k ≤ 3 ^ (2 * q) := by
      rw [hk_eq, hr0, add_zero, h8, h9]
      exact Nat.pow_le_pow_left (by omega) q
    have hclog : Nat.clog 3 n ≤ 2 * q := Nat.clog_le_of_le_pow (le_trans hn_le hpow)
    change 3 * Nat.clog 3 n ≤ 2 * k
    omega
  · have hq6 : 6 ≤ q := by omega
    have hpow : 2 ^ k ≤ 3 ^ (2 * q) := by
      rw [hk_eq, hr1, pow_succ', h8, h9]
      exact two_mul_eight_pow_le_nine_pow hq6
    have hclog : Nat.clog 3 n ≤ 2 * q := Nat.clog_le_of_le_pow (le_trans hn_le hpow)
    change 3 * Nat.clog 3 n ≤ 2 * k
    omega
  · have hq3 : 3 ≤ q := by omega
    have hpow : 2 ^ k ≤ 3 ^ (2 * q + 1) := by
      rw [hk_eq, hr2, pow_add, pow_succ' 3 (2 * q), h8, h9]
      have h4 : 2 ^ 2 = 4 := by norm_num
      rw [h4, mul_comm (8 ^ q) 4]
      exact four_mul_eight_pow_le_three_mul_nine_pow hq3
    have hclog : Nat.clog 3 n ≤ 2 * q + 1 := Nat.clog_le_of_le_pow (le_trans hn_le hpow)
    change 3 * Nat.clog 3 n ≤ 2 * k
    omega

/-- Sharpness of the `2 ^ 16` threshold: at `n = 2 ^ 16`, `2 ⌈log_2 n⌉ = 32 < 33 = 3 ⌈log_3 n⌉`
(Table 1, `main.tex:673`). -/
theorem slls2_lt_slls3_at_pow_16 :
    2 * Nat.clog 2 (2 ^ 16) < 3 * Nat.clog 3 (2 ^ 16) := by
  rw [Nat.clog_pow 2 16 (by omega),
    clog_eq_of_pow_lt_le (b := 3) (k := 11) (by omega) (by omega) (by norm_num) (by norm_num)]
  norm_num

/-- Sharp strict repair of `main.tex:639`: for all `n > 2 ^ 27`,
`3 * Nat.clog 3 n < 2 * Nat.clog 2 n` (sharp by `slls3_eq_slls2_at_pow_27`). -/
theorem slls3_lt_slls2_of_gt_pow_27 {n : ℕ} (hn : 2 ^ 27 < n) :
    3 * Nat.clog 3 n < 2 * Nat.clog 2 n := by
  let k := Nat.clog 2 n
  have hk28 : 28 ≤ k := by
    by_contra hnot
    have hle : k ≤ 27 := by omega
    have := le_trans (Nat.le_pow_clog (by omega : 1 < 2) n) (Nat.pow_le_pow_right (by omega) hle)
    omega
  have hn_le : n ≤ 2 ^ k := Nat.le_pow_clog (by omega : 1 < 2) n
  let q := k / 3
  let r := k % 3
  have hk_eq : k = 3 * q + r := (Nat.div_add_mod k 3).symm
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have h8 : 2 ^ (3 * q) = 8 ^ q := by rw [pow_mul]; norm_num
  have h9 : 3 ^ (2 * q) = 9 ^ q := by rw [pow_mul]; norm_num
  rcases hr with hr0 | hr1 | hr2
  · have hq10 : 10 ≤ q := by omega
    have hpow : 2 ^ k ≤ 3 ^ (2 * q - 1) := by
      have h3 := three_mul_eight_pow_le_nine_pow hq10
      rw [← h8, ← h9] at h3
      have hsplit : 3 ^ (2 * q) = 3 * 3 ^ (2 * q - 1) := by
        conv_lhs => rw [show 2 * q = (2 * q - 1) + 1 by omega, pow_succ']
      rw [hsplit] at h3
      rw [hk_eq, hr0, add_zero]
      omega
    have hclog : Nat.clog 3 n ≤ 2 * q - 1 := Nat.clog_le_of_le_pow (le_trans hn_le hpow)
    change 3 * Nat.clog 3 n < 2 * k
    omega
  · have hq6 : 6 ≤ q := by omega
    have hpow : 2 ^ k ≤ 3 ^ (2 * q) := by
      rw [hk_eq, hr1, pow_succ', h8, h9]
      exact two_mul_eight_pow_le_nine_pow hq6
    have hclog : Nat.clog 3 n ≤ 2 * q := Nat.clog_le_of_le_pow (le_trans hn_le hpow)
    change 3 * Nat.clog 3 n < 2 * k
    omega
  · have hq3 : 3 ≤ q := by omega
    have hpow : 2 ^ k ≤ 3 ^ (2 * q + 1) := by
      rw [hk_eq, hr2, pow_add, pow_succ' 3 (2 * q), h8, h9]
      have h4 : 2 ^ 2 = 4 := by norm_num
      rw [h4, mul_comm (8 ^ q) 4]
      exact four_mul_eight_pow_le_three_mul_nine_pow hq3
    have hclog : Nat.clog 3 n ≤ 2 * q + 1 := Nat.clog_le_of_le_pow (le_trans hn_le hpow)
    change 3 * Nat.clog 3 n < 2 * k
    omega

/-! ### Complete verification of Table 1 (`fig_sizes`, `main.tex:647-673`) -/

/-- Exact positional certificate size function of `SLLS_b` (`1` at `n = 1`, `b * ⌈log_b n⌉` for
`n ≥ 2`). -/
@[expose] def sllsCertSizeFormula (b n : ℕ) : ℕ :=
  if n = 1 then 1 else b * Nat.clog b n

/-- `sllsCertSizeFormula b n.val` equals the exact out-neighborhood cardinality of the `SLLS_b`
certificate pool for every base `b ≥ 2` and every `n : ℕ+`. -/
theorem sllsPositionalCert_card_eq_formula (b : ℕ) (hb : 2 ≤ b) (n : ℕ+) :
    (outNeighborhoodFinset (sllsOut b hb) (sllsCertPoolFinset b hb n)).card =
      sllsCertSizeFormula b n.val := by
  unfold sllsCertSizeFormula
  by_cases hn1 : n.val = 1
  · have hn : n = 1 := PNat.eq hn1
    subst hn
    simpa using sllsPositionalCert_card_one b hb
  · have h2 : 2 ≤ n.val := by have := n.pos; omega
    simp only [hn1, ↓reduceIte]
    exact sllsPositionalCert_card b hb h2

/-- All 54 boundary rows `(N, size_2, size_3)` of Table 1 (`fig_sizes`, `main.tex:647-673`). -/
@[expose] def table1Entries : List (ℕ × ℕ × ℕ) :=
  [ (1, 1, 1), (2, 2, 3), (3, 4, 3), (4, 4, 6), (8, 6, 6), (9, 8, 6),
    (16, 8, 9), (27, 10, 9), (32, 10, 12), (64, 12, 12), (81, 14, 12),
    (128, 14, 15), (243, 16, 15), (256, 16, 18), (512, 18, 18), (729, 20, 18),
    (1024, 20, 21), (2048, 22, 21), (2187, 24, 21), (4096, 24, 24), (6561, 26, 24),
    (8192, 26, 27), (16384, 28, 27), (19683, 30, 27), (32768, 30, 30),
    (59049, 32, 30), (65536, 32, 33),
    (131072, 34, 33), (177147, 36, 33), (262144, 36, 36), (524288, 38, 36),
    (531441, 40, 36), (1048576, 40, 39), (1594323, 42, 39), (2097152, 42, 42),
    (4194304, 44, 42), (4782969, 46, 42), (8388608, 46, 45), (14348907, 48, 45),
    (16777216, 48, 48), (33554432, 50, 48), (43046721, 52, 48), (67108864, 52, 51),
    (129140163, 54, 51), (134217728, 54, 54), (268435456, 56, 54),
    (387420489, 58, 54), (536870912, 58, 57), (1073741824, 60, 57),
    (1162261467, 62, 57), (2147483648, 62, 60), (3486784401, 64, 60),
    (4294967296, 64, 63), (8589934592, 66, 63) ]

private theorem table1_row_ok {n k2 k3 : ℕ} (hn : n ≠ 1) (hk2 : 1 ≤ k2) (hk3 : 1 ≤ k3)
    (h2lo : 2 ^ (k2 - 1) < n) (h2hi : n ≤ 2 ^ k2)
    (h3lo : 3 ^ (k3 - 1) < n) (h3hi : n ≤ 3 ^ k3) :
    sllsCertSizeFormula 2 n = 2 * k2 ∧ sllsCertSizeFormula 3 n = 3 * k3 := by
  unfold sllsCertSizeFormula
  simp only [hn, ↓reduceIte]
  rw [clog_eq_of_pow_lt_le (b := 2) (by omega) hk2 h2lo h2hi,
    clog_eq_of_pow_lt_le (b := 3) (by omega) hk3 h3lo h3hi]
  exact ⟨rfl, rfl⟩

/-- Every one of the 54 rows in Table 1 (`fig_sizes`, `main.tex:647-673`) matches the exact
positional certificate sizes of `SLLS_2` and `SLLS_3`. -/
theorem table1_entries_verified :
    ∀ e ∈ table1Entries,
      sllsCertSizeFormula 2 e.1 = e.2.1 ∧ sllsCertSizeFormula 3 e.1 = e.2.2 := by
  intro e he
  simp only [table1Entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · simp [sllsCertSizeFormula]
  · exact table1_row_ok (k2 := 1) (k3 := 1) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 2) (k3 := 1) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 2) (k3 := 2) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 3) (k3 := 2) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 4) (k3 := 2) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 4) (k3 := 3) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 5) (k3 := 3) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 5) (k3 := 4) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 6) (k3 := 4) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 7) (k3 := 4) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 7) (k3 := 5) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 8) (k3 := 5) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 8) (k3 := 6) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 9) (k3 := 6) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 10) (k3 := 6) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 10) (k3 := 7) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 11) (k3 := 7) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 12) (k3 := 7) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 12) (k3 := 8) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 13) (k3 := 8) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 13) (k3 := 9) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 14) (k3 := 9) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 15) (k3 := 9) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 15) (k3 := 10) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 16) (k3 := 10) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 16) (k3 := 11) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 17) (k3 := 11) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 18) (k3 := 11) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 18) (k3 := 12) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 19) (k3 := 12) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 20) (k3 := 12) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 20) (k3 := 13) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 21) (k3 := 13) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 21) (k3 := 14) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 22) (k3 := 14) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 23) (k3 := 14) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 23) (k3 := 15) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 24) (k3 := 15) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 24) (k3 := 16) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 25) (k3 := 16) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 26) (k3 := 16) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 26) (k3 := 17) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 27) (k3 := 17) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 27) (k3 := 18) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 28) (k3 := 18) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 29) (k3 := 18) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 29) (k3 := 19) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 30) (k3 := 19) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 31) (k3 := 19) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 31) (k3 := 20) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 32) (k3 := 20) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 32) (k3 := 21) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table1_row_ok (k2 := 33) (k3 := 21) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The 9 highlighted rows of Table 1 (`fig_sizes`, `main.tex:647-673`) are precisely the boundary
entries where `SLLS_2` has strictly smaller positional certificate size than `SLLS_3`. -/
theorem table1_highlighted_rows :
    (table1Entries.filter (fun e ↦ e.2.1 < e.2.2)).map Prod.fst =
      [2, 4, 16, 32, 128, 256, 1024, 8192, 65536] := by
  decide

/-! ### Optimality of base `3` among all integer bases `b ≥ 2` (`main.tex:681`) -/

/-- `b ^ 3 < 3 ^ b` for all integers `b ≥ 4`. -/
theorem pow_cube_lt_three_pow {b : ℕ} (hb : 4 ≤ b) : b ^ 3 < 3 ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  clear hb
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ 3 (4 + d)]
    have hpoly : (4 + d + 1) ^ 3 < 3 * (4 + d) ^ 3 := by
      have hexp : (4 + d + 1) ^ 3 = (4 + d) ^ 3 + 3 * (4 + d) ^ 2 + 3 * (4 + d) + 1 := by ring
      have hsq : 4 * (4 + d) ^ 2 ≤ (4 + d) ^ 3 := by
        rw [show (4 + d) ^ 3 = (4 + d) * (4 + d) ^ 2 by ring]
        exact Nat.mul_le_mul_right _ (by omega)
      nlinarith
    omega

/-- `b ^ 2 < 2 ^ b` for all integers `b ≥ 5`. -/
theorem pow_sq_lt_two_pow {b : ℕ} (hb : 5 ≤ b) : b ^ 2 < 2 ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  clear hb
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ 2 (5 + d)]
    have hpoly : (5 + d + 1) ^ 2 < 2 * (5 + d) ^ 2 := by
      have hexp : (5 + d + 1) ^ 2 = (5 + d) ^ 2 + 2 * (5 + d) + 1 := by ring
      have hsq : 5 * (5 + d) ≤ (5 + d) ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    omega

/-- Base `3` uniquely minimizes the asymptotic growth rate `b / log b` over all integer bases
`b ≥ 2` (`main.tex:681`). -/
theorem three_div_log_three_lt {b : ℕ} (hb : 2 ≤ b) (hb3 : b ≠ 3) :
    (3 : ℝ) / Real.log 3 < (b : ℝ) / Real.log b := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  rw [div_lt_div_iff₀ hlog3 hlogb]
  have hcase : b = 2 ∨ 4 ≤ b := by omega
  rcases hcase with rfl | hb4
  · have hpow : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    norm_num at hlog ⊢
    linarith
  · have hpow_nat : b ^ 3 < 3 ^ b := pow_cube_lt_three_pow hb4
    have hpow : (b : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ b := by exact_mod_cast hpow_nat
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith

/-- Bases `2` and `4` have identical asymptotic growth rate `2 / log 2 = 4 / log 4`. -/
theorem two_div_log_two_eq_four : (2 : ℝ) / Real.log 2 = (4 : ℝ) / Real.log 4 := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [hlog4]
  field_simp
  norm_num

/-- Base `2` strictly beats every integer base `b ≥ 5` (`main.tex:681`). -/
theorem two_div_log_two_lt_of_ge_five {b : ℕ} (hb : 5 ≤ b) :
    (2 : ℝ) / Real.log 2 < (b : ℝ) / Real.log b := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  rw [div_lt_div_iff₀ hlog2 hlogb]
  have hpow : (b : ℝ) ^ (2 : ℕ) < (2 : ℝ) ^ b := by exact_mod_cast pow_sq_lt_two_pow hb
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Asymptotic growth rate of `b * Nat.clog b n`: `(b * ⌈log_b n⌉) / log n → b / log b` as
`n → ∞` (`main.tex:681`). -/
theorem tendsto_sllsb_div_log {b : ℕ} (hb : 2 ≤ b) :
    Filter.Tendsto (fun n : ℕ ↦ ((b * Nat.clog b n : ℕ) : ℝ) / Real.log n)
      Filter.atTop (nhds ((b : ℝ) / Real.log b)) := by
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlog_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hhi_lim : Filter.Tendsto (fun n : ℕ ↦ (b : ℝ) / Real.log b + (b : ℝ) / Real.log n)
      Filter.atTop (nhds ((b : ℝ) / Real.log b + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_atTop)
  rw [add_zero] at hhi_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hle_pow : (n : ℝ) ≤ (b : ℝ) ^ (Nat.clog b n) := by
      exact_mod_cast Nat.le_pow_clog (by omega : 1 < b) n
    have hlog_le : Real.log n ≤ (Nat.clog b n : ℝ) * Real.log b := by
      have h := Real.log_le_log (by positivity) hle_pow
      rwa [Real.log_pow] at h
    rw [Nat.cast_mul, div_le_div_iff₀ hlogb_pos hlogn_pos]
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hc_pos : 1 ≤ Nat.clog b n := Nat.clog_pos (by omega) (by omega)
    have hpow_lt : (b : ℝ) ^ (Nat.clog b n - 1) < (n : ℝ) := by
      have h := Nat.pow_pred_clog_lt_self b (by omega : 1 < n)
      rw [Nat.pred_eq_sub_one] at h
      exact_mod_cast h
    have hlog_lt : ((Nat.clog b n - 1 : ℕ) : ℝ) * Real.log b < Real.log n := by
      have h := Real.log_lt_log (by positivity) hpow_lt
      rwa [Real.log_pow] at h
    have hcast : ((Nat.clog b n - 1 : ℕ) : ℝ) = (Nat.clog b n : ℝ) - 1 := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one]
    rw [hcast] at hlog_lt
    have hdiv_lt : (Nat.clog b n : ℝ) < Real.log n / Real.log b + 1 := by
      have : (Nat.clog b n : ℝ) - 1 < Real.log n / Real.log b :=
        (lt_div_iff₀ hlogb_pos).mpr hlog_lt
      linarith
    have hmul : (b : ℝ) * (Nat.clog b n : ℝ) ≤ (b : ℝ) * (Real.log n / Real.log b + 1) :=
      mul_le_mul_of_nonneg_left (le_of_lt hdiv_lt) (by positivity)
    rw [Nat.cast_mul]
    calc ((b : ℝ) * (Nat.clog b n : ℝ)) / Real.log n
        ≤ ((b : ℝ) * (Real.log n / Real.log b + 1)) / Real.log n :=
          div_le_div_of_nonneg_right hmul (le_of_lt hlogn_pos)
      _ = (b : ℝ) / Real.log b + (b : ℝ) / Real.log n := by
          have hne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlogn_pos
          field_simp

/-- Eventual strict dominance of `SLLS_3` over every other base `SLLS_b` (`b ≥ 2, b ≠ 3`,
`main.tex:681`). -/
theorem slls3_eventually_lt_sllsb {b : ℕ} (hb : 2 ≤ b) (hb3 : b ≠ 3) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 3 * Nat.clog 3 n < b * Nat.clog b n := by
  have hlt := three_div_log_three_lt hb hb3
  let ε := ((b : ℝ) / Real.log b - (3 : ℝ) / Real.log 3) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have h3 := (Metric.tendsto_atTop.mp (tendsto_sllsb_div_log (b := 3) (by omega))) ε hε
  have hb_lim := (Metric.tendsto_atTop.mp (tendsto_sllsb_div_log hb)) ε hε
  rcases h3 with ⟨N₁, hN₁⟩
  rcases hb_lim with ⟨N₂, hN₂⟩
  refine ⟨max (max N₁ N₂) 2, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ 2)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ 2)) hn
  have hn2' : 2 ≤ n := le_trans (le_max_right _ 2) hn
  have hd3 := hN₁ n hn1
  have hdb := hN₂ n hn2
  rw [Real.dist_eq, abs_lt] at hd3 hdb
  have hratio_lt : ((3 * Nat.clog 3 n : ℕ) : ℝ) / Real.log n <
      ((b * Nat.clog b n : ℕ) : ℝ) / Real.log n := by
    dsimp only [ε] at hd3 hdb
    linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hreal : ((3 * Nat.clog 3 n : ℕ) : ℝ) < ((b * Nat.clog b n : ℕ) : ℝ) :=
    (div_lt_div_iff_of_pos_right hlogn_pos).mp hratio_lt
  exact_mod_cast hreal

/-! ### Complete ternary tree inefficiency (`main.tex:687-694`, Fig. 13) -/

/-- Node of a complete ternary tree of depth `d`: a `Fin 3`-path of length `≤ d` from the root
`[]` (`main.tex:692`). Nodes of length `< d` are internal; nodes of length `d` are leaves/sinks. -/
abbrev TernaryNode (d : ℕ) : Type := { l : List (Fin 3) // l.length ≤ d }

/-- Directed edge relation of the complete ternary tree of depth `d`: each internal node `u`
(`u.1.length < d`) has directed edges to its 3 children `u.1 ++ [c]` (`c : Fin 3`). -/
def ternaryTreeDigraph (d : ℕ) : Digraph (TernaryNode d) where
  Adj u w := ∃ c : Fin 3, w.1 = u.1 ++ [c]

/-- Finite out-neighbor `Finset` of a node in the complete ternary tree of depth `d`. -/
def ternaryTreeOut (d : ℕ) (u : TernaryNode d) : Finset (TernaryNode d) :=
  if h : u.1.length < d then
    Finset.univ.image (fun c : Fin 3 ↦ ⟨u.1 ++ [c], by simp; omega⟩)
  else
    ∅

/-- `ternaryTreeOut d` enumerates the exact out-neighbors in `ternaryTreeDigraph d`. -/
theorem ternaryTreeDigraph_adj_iff_mem_out (d : ℕ) (u w : TernaryNode d) :
    (ternaryTreeDigraph d).Adj u w ↔ w ∈ ternaryTreeOut d u := by
  unfold ternaryTreeDigraph ternaryTreeOut
  constructor
  · rintro ⟨c, hc⟩
    have hlt : u.1.length < d := by
      have hw := w.2
      rw [hc, List.length_append, List.length_singleton] at hw
      omega
    simp only [hlt, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨c, Subtype.ext hc.symm⟩
  · intro hw
    split_ifs at hw with hlt
    · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨c, rfl⟩
      exact ⟨c, rfl⟩
    · simp at hw

/-- Internal ancestor path from the root `[]` to the parent (depth `d - 1`) of a leaf `l`
(`l.length = d`): prefixes `l.take k` for `k = 0, ..., d - 1`. -/
def ternaryLeafParentPath (d : ℕ) (l : List (Fin 3)) (hl : l.length = d) :
    Finset (TernaryNode d) :=
  (Finset.range d).image (fun k ↦ ⟨l.take k, by simp [hl]⟩)

/-- Union of the internal root-to-leaf-parent paths for two leaves `l₁, l₂` of depth `d`. -/
def ternaryTwoPathPool (d : ℕ) (l₁ l₂ : List (Fin 3)) (h₁ : l₁.length = d) (h₂ : l₂.length = d) :
    Finset (TernaryNode d) :=
  ternaryLeafParentPath d l₁ h₁ ∪ ternaryLeafParentPath d l₂ h₂

/-- Ternary tree inefficiency (`main.tex:687-694`, Fig. 13): in a complete ternary tree of depth
`d ≥ 1` (encoding `3 ^ d` leaves so `d = ⌈log_3 (3 ^ d)⌉`), the union of two root-to-leaf-parent
paths whose leaves lie in distinct top-level subtrees (`l₁[0] ≠ l₂[0]`) has out-neighborhood of
exact cardinality `4 * d - 1` (strictly exceeding `3 * d` for all `d ≥ 2`). -/
theorem ternaryTwoPathPool_out_card {d : ℕ} (hd : 1 ≤ d)
    (l₁ l₂ : List (Fin 3)) (h₁ : l₁.length = d) (h₂ : l₂.length = d)
    (hdiff : l₁.head? ≠ l₂.head?) :
    (outNeighborhoodFinset (ternaryTreeOut d) (ternaryTwoPathPool d l₁ l₂ h₁ h₂)).card =
      4 * d - 1 := by
  let P := ternaryTwoPathPool d l₁ l₂ h₁ h₂
  have hmem_P : ∀ u : TernaryNode d, u ∈ P ↔
      u.1.length < d ∧ (u.1 = l₁.take u.1.length ∨ u.1 = l₂.take u.1.length) := by
    intro u
    simp only [P, ternaryTwoPathPool, ternaryLeafParentPath, Finset.mem_union, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro (⟨k, hk, heq⟩ | ⟨k, hk, heq⟩)
      · have hu1 : u.1 = l₁.take k := congrArg Subtype.val heq.symm
        have hlen : u.1.length = k := by
          rw [hu1, List.length_take, h₁]; exact Nat.min_eq_left (le_of_lt hk)
        exact ⟨hlen ▸ hk, Or.inl (hlen ▸ hu1)⟩
      · have hu1 : u.1 = l₂.take k := congrArg Subtype.val heq.symm
        have hlen : u.1.length = k := by
          rw [hu1, List.length_take, h₂]; exact Nat.min_eq_left (le_of_lt hk)
        exact ⟨hlen ▸ hk, Or.inr (hlen ▸ hu1)⟩
    · rintro ⟨hlt, heq | heq⟩
      · exact Or.inl ⟨u.1.length, hlt, Subtype.ext heq.symm⟩
      · exact Or.inr ⟨u.1.length, hlt, Subtype.ext heq.symm⟩
  have htake_ne : ∀ k : ℕ, 1 ≤ k → k ≤ d → l₁.take k ≠ l₂.take k := by
    intro k hk1 hkd heq
    apply hdiff
    have h1_hd : (l₁.take k).head? = l₁.head? := by
      cases l₁ with
      | nil => simp at h₁; omega
      | cons a as => cases k with | zero => omega | succ k => rfl
    have h2_hd : (l₂.take k).head? = l₂.head? := by
      cases l₂ with
      | nil => simp at h₂; omega
      | cons a as => cases k with | zero => omega | succ k => rfl
    rw [← h1_hd, ← h2_hd, heq]
  have hroot_mem : (⟨[], Nat.zero_le d⟩ : TernaryNode d) ∈ P :=
    (hmem_P _).mpr ⟨by simp; omega, Or.inl rfl⟩
  have hdisj_children : ∀ u₁ u₂ : TernaryNode d, u₁ ≠ u₂ →
      Disjoint (ternaryTreeOut d u₁) (ternaryTreeOut d u₂) := by
    intro u₁ u₂ hne
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [← ternaryTreeDigraph_adj_iff_mem_out] at hw1 hw2
    rcases hw1 with ⟨c₁, hc₁⟩
    rcases hw2 with ⟨c₂, hc₂⟩
    have hcat : u₁.1 ++ [c₁] = u₂.1 ++ [c₂] := hc₁.symm.trans hc₂
    have hu_eq : u₁.1 = u₂.1 := (List.append_inj_left' hcat (by simp))
    exact hne (Subtype.ext hu_eq)
  have hout_card_all : ∀ u ∈ P, (ternaryTreeOut d u).card = 3 := by
    intro u hu
    have hlt := ((hmem_P u).mp hu).1
    unfold ternaryTreeOut
    simp only [hlt, ↓reduceDIte]
    rw [Finset.card_image_of_injective]
    · simp
    · intro c₁ c₂ heq
      have h1 := congrArg Subtype.val heq
      have h2 := List.append_cancel_left h1
      exact List.cons.inj h2 |>.1
  have hP_card : P.card = 2 * d - 1 := by
    let P₁ := ternaryLeafParentPath d l₁ h₁
    let P₂ := ternaryLeafParentPath d l₂ h₂
    have hcard1 : P₁.card = d := by
      unfold P₁ ternaryLeafParentPath
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range d
      · intro i hi j hj hij
        rw [Finset.mem_coe, Finset.mem_range] at hi hj
        have hlen := congrArg (fun x : TernaryNode d ↦ x.1.length) hij
        simp only [List.length_take, h₁] at hlen
        omega
    have hcard2 : P₂.card = d := by
      unfold P₂ ternaryLeafParentPath
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range d
      · intro i hi j hj hij
        rw [Finset.mem_coe, Finset.mem_range] at hi hj
        have hlen := congrArg (fun x : TernaryNode d ↦ x.1.length) hij
        simp only [List.length_take, h₂] at hlen
        omega
    have hinter : P₁ ∩ P₂ = {⟨[], Nat.zero_le d⟩} := by
      ext u
      simp only [P₁, P₂, ternaryLeafParentPath, Finset.mem_inter, Finset.mem_image,
        Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨i, hi, hi_eq⟩, ⟨j, hj, hj_eq⟩⟩
        have hu1 : u.1 = l₁.take i := congrArg Subtype.val hi_eq.symm
        have hu2 : u.1 = l₂.take j := congrArg Subtype.val hj_eq.symm
        have hij : i = j := by
          have hl1 : u.1.length = i := by
            rw [hu1, List.length_take, h₁]; exact Nat.min_eq_left (le_of_lt hi)
          have hl2 : u.1.length = j := by
            rw [hu2, List.length_take, h₂]; exact Nat.min_eq_left (le_of_lt hj)
          omega
        subst hij
        have hi0 : i = 0 := by
          by_contra hne0
          exact htake_ne i (by omega) (le_of_lt hi) (hu1.symm.trans hu2)
        subst hi0
        exact Subtype.ext (by simpa using hu1)
      · rintro rfl
        exact ⟨⟨0, hd, Subtype.ext rfl⟩, ⟨0, hd, Subtype.ext rfl⟩⟩
    have hcu := Finset.card_union_add_card_inter P₁ P₂
    rw [hcard1, hcard2, hinter, Finset.card_singleton] at hcu
    change (P₁ ∪ P₂).card = 2 * d - 1
    omega
  have hall_children_card : (P.biUnion (ternaryTreeOut d)).card = 3 * P.card := by
    rw [Finset.card_biUnion (fun x _ y _ hxy ↦ hdisj_children x y hxy)]
    rw [Finset.sum_congr rfl (fun u hu ↦ hout_card_all u hu), Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hinter_eq : (P.biUnion (ternaryTreeOut d)) ∩ P = P.erase ⟨[], Nat.zero_le d⟩ := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro ⟨⟨u, _, hw_out⟩, hwP⟩
      refine ⟨?_, hwP⟩
      rintro rfl
      rw [← ternaryTreeDigraph_adj_iff_mem_out] at hw_out
      rcases hw_out with ⟨c, hc⟩
      have := congrArg List.length hc
      simp at this
    · rintro ⟨hne, hwP⟩
      refine ⟨?_, hwP⟩
      have hwlen_pos : 0 < w.1.length := by
        cases h : w.1 with
        | nil => exact absurd (Subtype.ext h) hne
        | cons _ _ => simp
      obtain ⟨hwlt, hweq | hweq⟩ := (hmem_P w).mp hwP
      · let u : TernaryNode d := ⟨l₁.take (w.1.length - 1), by simp [h₁]⟩
        refine ⟨u, (hmem_P u).mpr ⟨by simp [u, h₁]; omega, Or.inl (by simp [u, h₁])⟩, ?_⟩
        rw [← ternaryTreeDigraph_adj_iff_mem_out]
        have hlt1 : w.1.length - 1 < l₁.length := by omega
        refine ⟨l₁[w.1.length - 1]'hlt1, ?_⟩
        conv_lhs => rw [hweq]
        have hsucc : w.1.length = (w.1.length - 1) + 1 := by omega
        conv_lhs => rw [hsucc]
        exact List.take_succ_eq_append_getElem hlt1
      · let u : TernaryNode d := ⟨l₂.take (w.1.length - 1), by simp [h₂]⟩
        refine ⟨u, (hmem_P u).mpr ⟨by simp [u, h₂]; omega, Or.inr (by simp [u, h₂])⟩, ?_⟩
        rw [← ternaryTreeDigraph_adj_iff_mem_out]
        have hlt2 : w.1.length - 1 < l₂.length := by omega
        refine ⟨l₂[w.1.length - 1]'hlt2, ?_⟩
        conv_lhs => rw [hweq]
        have hsucc : w.1.length = (w.1.length - 1) + 1 := by omega
        conv_lhs => rw [hsucc]
        exact List.take_succ_eq_append_getElem hlt2
  have hout_eq : outNeighborhoodFinset (ternaryTreeOut d) P =
      (P.biUnion (ternaryTreeOut d)) \ P := by
    ext x
    simp only [mem_outNeighborhoodFinset, Finset.mem_sdiff, Finset.mem_biUnion, and_comm]
  rw [show outNeighborhoodFinset (ternaryTreeOut d) (ternaryTwoPathPool d l₁ l₂ h₁ h₂) =
      (P.biUnion (ternaryTreeOut d)) \ P from hout_eq]
  have hsdiff := Finset.card_sdiff_add_card_inter (P.biUnion (ternaryTreeOut d)) P
  rw [hall_children_card, hinter_eq, Finset.card_erase_of_mem hroot_mem, hP_card] at hsdiff
  omega

end Papers.arxiv_2308_15058
