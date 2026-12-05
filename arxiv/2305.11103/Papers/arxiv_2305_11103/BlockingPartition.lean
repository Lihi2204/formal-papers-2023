module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Thiru Senthil, "Blockwise inversion and
   algorithms for inverting large partitioned matrices", arXiv:2305.11103,
   https://arxiv.org/abs/2305.11103. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Ring

/-!
# Combinatorial Blocking, Bit Helpers, Provisional Buffers, and Heterogeneous Block Partitions

This module formalizes the `{2, 3, 4}` blocking scheme, binary bit-weight and trailing-zero
utilities, provisional buffer dimension layouts, and heterogeneous dyadic block-matrix
partitions from Sections 5.1--5.3 and 5.5 of R. Thiru Senthil,
*"Blockwise inversion and algorithms for inverting large partitioned matrices"*
(`arXiv:2305.11103`), under standard Lean axioms.

## Main declarations

- **Section 5.1 (`{2, 3, 4}` blocking scheme)**:
  `numBlocks`, `blockSizes`, `two_le_blockSizes`, `blockSizes_le_four`,
  `blockSizes_mem_two_three_four`, `sum_blockSizes_eq`, `BlockIndex`, `blockIndexEquiv`.
- **Binary utilities (`bitWeight`, `bitTrailingZeros`)**:
  `bitWeight`, `bitTrailingZeros`, `bitWeight_xor_two_pow_of_testBit`, `bitWeight_xor_le`,
  `two_pow_bitTrailingZeros_dvd`, `not_two_pow_succ_bitTrailingZeros_dvd`.
- **Section 5.3 (Provisional buffer dimensions `T_1, ..., T_k`)**:
  `numProvisionalSets`, `numProvisionalSets_eq_log_numBlocks`, `ProvisionalSpec`,
  `provisionalSpec`, `provisionalSpec_lrBlockRows`, `provisionalSpec_sBlockRows`,
  `provisionalSpec_block_partition`.
- **Sections 5.2 and 5.5 (Heterogeneous block matrices and Fox compatibility)**:
  `BlockMatrix`, `BlockGrid`, `blockGridEquiv`, `blockGridMul`,
  `blockGridEquiv_blockGridMul`, `quadrantIdxA`, `quadrantIdxD`, `quadrantPartitionEquiv`,
  `sizesA`, `sizesD`, `subblockA`, `subblockB`, `subblockC`, `subblockD`, `subblockX`,
  and heterogeneous block-multiplication compatibility lemmas.

## Source correspondence

- Section 5.1, Eq. (8) and Table 2: `numBlocks`, `blockSizes`, `two_le_blockSizes`,
  `blockSizes_le_four`, `sum_blockSizes_eq`, `blockSizes_table_rows`.
- Section 5.3: `numProvisionalSets`, `ProvisionalSpec`, `provisionalSpec`,
  `provisionalSpec_lrBlockRows`, `provisionalSpec_sBlockRows`.
- Sections 5.2 and 5.5, Eqs. (9)--(12): `quadrantIdxA`, `quadrantIdxD`,
  `quadrantPartitionEquiv`, `BlockGrid`, `blockGridMul`, `blockGridEquiv_blockGridMul`.
-/

@[expose] public section

namespace Papers.arxiv_2305_11103

/-! ### 1. Section 5.1: The `{2, 3, 4}` Blocking Scheme -/

section BlockingScheme

/-- Number of diagonal blocks `N_k(m) = 2 ^ (Nat.log 2 m - 1)` for a matrix of order `m`. -/
def numBlocks (m : ℕ) : ℕ :=
  2 ^ (Nat.log 2 m - 1)

/-- Definitional formula for `numBlocks`. -/
theorem numBlocks_def (m : ℕ) : numBlocks m = 2 ^ (Nat.log 2 m - 1) := rfl

/-- `numBlocks m` is always positive. -/
theorem numBlocks_pos (m : ℕ) : 0 < numBlocks m := by
  unfold numBlocks; exact Nat.two_pow_pos _

/-- For `m ≥ 2`, `2 * numBlocks m ≤ m`. -/
theorem two_mul_numBlocks_le {m : ℕ} (hm : 2 ≤ m) : 2 * numBlocks m ≤ m := by
  have hlog : 1 ≤ Nat.log 2 m := Nat.log_pos (by decide) hm
  have hpow : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hmul : 2 * numBlocks m = 2 ^ Nat.log 2 m := by
    unfold numBlocks; rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (2 ^ ·) (by omega)
  omega

/-- For `m ≥ 2`, `m < 4 * numBlocks m`. -/
theorem lt_four_mul_numBlocks {m : ℕ} (hm : 2 ≤ m) : m < 4 * numBlocks m := by
  have hlog : 1 ≤ Nat.log 2 m := Nat.log_pos (by decide) hm
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
  have hmul : 4 * numBlocks m = 2 ^ (Nat.log 2 m + 1) := by
    unfold numBlocks; have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
  omega

/-- For `m ≥ 2`, the quotient `m / numBlocks m` is at least `2`. -/
theorem two_le_div_numBlocks {m : ℕ} (hm : 2 ≤ m) : 2 ≤ m / numBlocks m :=
  (Nat.le_div_iff_mul_le (numBlocks_pos m)).2 (two_mul_numBlocks_le hm)

/-- For `m ≥ 2`, the quotient `m / numBlocks m` is at most `3`. -/
theorem div_numBlocks_le_three {m : ℕ} (hm : 2 ≤ m) : m / numBlocks m ≤ 3 := by
  have hlt : m / numBlocks m < 4 :=
    (Nat.div_lt_iff_lt_mul (numBlocks_pos m)).2 (lt_four_mul_numBlocks hm)
  omega

/-- Diagonal block sizes `m_0, ..., m_{N_k - 1}` for an `m × m` matrix, placing the smaller
quotient entries `m / N_k` first and the remainder entries `m / N_k + 1` last. -/
def blockSizes (m : ℕ) (i : Fin (numBlocks m)) : ℕ :=
  if i.val < numBlocks m - m % numBlocks m then m / numBlocks m else m / numBlocks m + 1

/-- Definitional formula for `blockSizes`. -/
theorem blockSizes_def (m : ℕ) (i : Fin (numBlocks m)) :
    blockSizes m i =
      if i.val < numBlocks m - m % numBlocks m then m / numBlocks m else m / numBlocks m + 1 :=
  rfl

/-- Alternative additive form of `blockSizes`. -/
theorem blockSizes_eq_add_ite (m : ℕ) (i : Fin (numBlocks m)) :
    blockSizes m i =
      m / numBlocks m + if numBlocks m - m % numBlocks m ≤ i.val then 1 else 0 := by
  unfold blockSizes; split_ifs with h1 h2 <;> omega

/-- Every diagonal block size for `m ≥ 2` is at least `2`. -/
theorem two_le_blockSizes {m : ℕ} (hm : 2 ≤ m) (i : Fin (numBlocks m)) :
    2 ≤ blockSizes m i := by
  rw [blockSizes_eq_add_ite]; have hq := two_le_div_numBlocks hm; omega

/-- Every diagonal block size for `m ≥ 2` is at most `4`. -/
theorem blockSizes_le_four {m : ℕ} (hm : 2 ≤ m) (i : Fin (numBlocks m)) :
    blockSizes m i ≤ 4 := by
  rw [blockSizes_eq_add_ite]; have hq := div_numBlocks_le_three hm; split_ifs <;> omega

/-- Every diagonal block size for `m ≥ 2` is strictly positive. -/
theorem blockSizes_pos {m : ℕ} (hm : 2 ≤ m) (i : Fin (numBlocks m)) :
    0 < blockSizes m i :=
  lt_of_lt_of_le (by decide) (two_le_blockSizes hm i)

/-- Every diagonal block size for `m ≥ 2` lies in `{2, 3, 4}`. -/
theorem blockSizes_mem_two_three_four {m : ℕ} (hm : 2 ≤ m) (i : Fin (numBlocks m)) :
    blockSizes m i ∈ ({2, 3, 4} : Finset ℕ) := by
  have hlo := two_le_blockSizes hm i; have hhi := blockSizes_le_four hm i
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- The diagonal block sizes of `blockSizes m` sum to `m`. -/
theorem sum_blockSizes_eq (m : ℕ) : ∑ i : Fin (numBlocks m), blockSizes m i = m := by
  have hr : m % numBlocks m ≤ numBlocks m := Nat.le_of_lt (Nat.mod_lt m (numBlocks_pos m))
  have hsum : ∑ i : Fin (numBlocks m), blockSizes m i =
      (∑ _i : Fin (numBlocks m), m / numBlocks m) +
        ∑ i : Fin (numBlocks m), (if numBlocks m - m % numBlocks m ≤ i.val then 1 else 0) := by
    simp_rw [blockSizes_eq_add_ite, Finset.sum_add_distrib]
  rw [hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have htail : ∑ i : Fin (numBlocks m),
      (if numBlocks m - m % numBlocks m ≤ i.val then 1 else 0) = m % numBlocks m := by
    rw [Fin.sum_univ_eq_sum_range
      (fun x => if numBlocks m - m % numBlocks m ≤ x then (1 : ℕ) else 0) (numBlocks m),
      ← Finset.sum_filter_ne_zero]
    have hflt : (Finset.range (numBlocks m)).filter
        (fun x => (if numBlocks m - m % numBlocks m ≤ x then (1 : ℕ) else 0) ≠ 0) =
        Finset.Ico (numBlocks m - m % numBlocks m) (numBlocks m) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; split_ifs <;> omega
    rw [hflt, Finset.sum_congr rfl (fun x hx => by
      simp only [Finset.mem_Ico] at hx; rw [ite_eq_left_iff]; omega)]
    rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]; omega
  rw [htail]; exact Nat.div_add_mod m (numBlocks m)

/-- No family of `{2, 3, 4}` blocks can partition a matrix of order `m < 2` with `k ≥ 1` blocks. -/
theorem no_two_three_four_partition_of_lt_two {k m : ℕ} (hk : 1 ≤ k) (hm : m < 2)
    (sizes : Fin k → ℕ) (hsizes : ∀ i, sizes i ∈ ({2, 3, 4} : Finset ℕ)) :
    ∑ i : Fin k, sizes i ≠ m := by
  intro hsum
  have hge : 2 * k ≤ ∑ i : Fin k, sizes i := by
    calc 2 * k = ∑ _i : Fin k, 2 := by
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]
      _ ≤ ∑ i : Fin k, sizes i := Finset.sum_le_sum fun i _ => by
          have hi := hsizes i; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; omega
  omega

/-- Concrete evaluation of `numBlocks` and `blockSizes` on small orders and benchmark sizes. -/
theorem blockSizes_table_rows :
    numBlocks 2 = 1 ∧ List.ofFn (blockSizes 2) = [2] ∧
    numBlocks 3 = 1 ∧ List.ofFn (blockSizes 3) = [3] ∧
    numBlocks 4 = 2 ∧ List.ofFn (blockSizes 4) = [2, 2] ∧
    numBlocks 5 = 2 ∧ List.ofFn (blockSizes 5) = [2, 3] ∧
    numBlocks 6 = 2 ∧ List.ofFn (blockSizes 6) = [3, 3] ∧
    numBlocks 7 = 2 ∧ List.ofFn (blockSizes 7) = [3, 4] ∧
    numBlocks 8 = 4 ∧ List.ofFn (blockSizes 8) = [2, 2, 2, 2] ∧
    numBlocks 9 = 4 ∧ List.ofFn (blockSizes 9) = [2, 2, 2, 3] ∧
    numBlocks 21 = 8 ∧ List.ofFn (blockSizes 21) = [2, 2, 2, 3, 3, 3, 3, 3] ∧
    numBlocks 100 = 2 ^ 5 ∧ numBlocks 10000 = 2 ^ 12 := by
  decide

/-- Dependent index space `Σ i : Fin k, Fin (sizes i)` for heterogeneous blocks. -/
abbrev BlockIndex {k : ℕ} (sizes : Fin k → ℕ) : Type := Σ i : Fin k, Fin (sizes i)

/-- Equivalence between `BlockIndex sizes` and `Fin (∑ i, sizes i)`. -/
def blockIndexEquiv {k : ℕ} (sizes : Fin k → ℕ) :
    BlockIndex sizes ≃ Fin (∑ i : Fin k, sizes i) := finSigmaFinEquiv

/-- Cardinality of `BlockIndex sizes`. -/
theorem card_blockIndex {k : ℕ} (sizes : Fin k → ℕ) :
    Fintype.card (BlockIndex sizes) = ∑ i : Fin k, sizes i :=
  Fintype.card_congr (blockIndexEquiv sizes) |>.trans (Fintype.card_fin _)

/-- Cardinality of `BlockIndex (blockSizes m)` equals `m`. -/
theorem card_blockIndex_blockSizes (m : ℕ) :
    Fintype.card (BlockIndex (blockSizes m)) = m := by rw [card_blockIndex, sum_blockSizes_eq]

end BlockingScheme

/-! ### 2. Binary Bit-Weight and Trailing-Zeros Helpers -/

section BitHelpers

/-- Number of `1`-bits (Hamming weight) in the binary expansion of `n`. -/
def bitWeight (n : ℕ) : ℕ := (Nat.bits n).count true

/-- Definitional formula for `bitWeight`. -/
theorem bitWeight_def (n : ℕ) : bitWeight n = (Nat.bits n).count true := rfl

@[simp, grind =] theorem bitWeight_zero : bitWeight 0 = 0 := rfl
@[simp, grind =] theorem bitWeight_one : bitWeight 1 = 1 := rfl

private theorem bits_ne_zero_eq {n : ℕ} (hn : n ≠ 0) :
    Nat.bits n = n.bodd :: Nat.bits (n / 2) := by
  conv_lhs => rw [← Nat.bit_bodd_div2 n]
  rw [Nat.div2_val, Nat.bits_append_bit]
  intro hdiv; by_contra hb
  have hnb : n.bodd = false := by cases h : n.bodd <;> simp_all
  have h0 : n = 0 := by
    have := Nat.bit_bodd_div2 n
    rw [Nat.div2_val, hdiv, hnb, Nat.bit_false] at this; exact this.symm
  exact hn h0

/-- Recursive formula for `bitWeight`. -/
theorem bitWeight_eq_bodd_add_div_two (n : ℕ) :
    bitWeight n = (if n.bodd then 1 else 0) + bitWeight (n / 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [bitWeight_def, bits_ne_zero_eq hn, List.count_cons, bitWeight_def]
    cases n.bodd <;> simp [Nat.add_comm]

@[simp, grind =] theorem bitWeight_two_mul (n : ℕ) : bitWeight (2 * n) = bitWeight n := by
  rw [bitWeight_eq_bodd_add_div_two]
  have hb : (2 * n).bodd = false := by simp [Nat.bodd]
  rw [hb, Nat.mul_div_right n (by decide)]; simp

@[simp, grind =] theorem bitWeight_two_mul_add_one (n : ℕ) :
    bitWeight (2 * n + 1) = bitWeight n + 1 := by
  rw [bitWeight_eq_bodd_add_div_two]
  have hb : (2 * n + 1).bodd = true := by simp [Nat.bodd]
  rw [hb, show (2 * n + 1) / 2 = n by omega]; simp [Nat.add_comm]

private theorem testBit_succ_eq_div_two (n b : ℕ) : n.testBit (b + 1) = (n / 2).testBit b := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-- Parity characterization of `testBit n 0`. -/
theorem testBit_zero_eq_decide (n : ℕ) : n.testBit 0 = decide (n % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- Bitwise XOR preserves upper bounds `2 ^ k`. -/
theorem xor_lt_two_pow {k x y : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    x ^^^ y < 2 ^ k := by
  refine Nat.lt_pow_two_of_testBit (x ^^^ y) fun j hj => ?_
  rw [Nat.testBit_xor,
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hj)),
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hj))]
  rfl

/-- Bitwise XOR equals zero iff operands coincide. -/
theorem xor_eq_zero_iff {a b : ℕ} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h; apply Nat.eq_of_testBit_eq; intro i
    have hi : (a ^^^ b).testBit i = false := by simp [h]
    rw [Nat.testBit_xor] at hi; cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  · rintro rfl; exact Nat.xor_self a

/-- For `n < 2 ^ k`, `bitWeight n` equals the count of set bits below `k`. -/
theorem bitWeight_eq_countP_range {k n : ℕ} (hn : n < 2 ^ k) :
    bitWeight n = (List.range k).countP (fun b => n.testBit b) := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; simp
  | succ k ih =>
    have hdiv : n / 2 < 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm] at hn; exact Nat.div_lt_of_lt_mul hn
    rw [bitWeight_eq_bodd_add_div_two, ih hdiv, List.range_succ_eq_map, List.countP_cons,
      List.countP_map]
    simp only [Function.comp_def, testBit_succ_eq_div_two]
    have hb : n.bodd = n.testBit 0 := rfl
    rw [hb]; cases n.testBit 0 <;> simp [Nat.add_comm]

/-- If `n < 2 ^ k`, then `bitWeight n ≤ k`. -/
theorem bitWeight_le_of_lt_two_pow {k n : ℕ} (hn : n < 2 ^ k) : bitWeight n ≤ k := by
  rw [bitWeight_eq_countP_range hn]; exact (List.countP_le_length).trans_eq List.length_range

@[simp, grind =] theorem bitWeight_eq_zero_iff {n : ℕ} : bitWeight n = 0 ↔ n = 0 := by
  constructor
  · intro h; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · rfl
      · rw [bitWeight_eq_bodd_add_div_two] at h
        have h1 : n.bodd = false := by cases hb : n.bodd <;> simp_all
        have hdiv : n / 2 = 0 :=
          ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) (by omega)
        have h0 : n = 0 := by
          have := Nat.bit_bodd_div2 n; rw [Nat.div2_val, hdiv, h1, Nat.bit_false] at this
          exact this.symm
        exact absurd h0 hn
  · rintro rfl; rfl

@[simp, grind =] theorem bitWeight_pos_iff {n : ℕ} : 0 < bitWeight n ↔ n ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, bitWeight_eq_zero_iff]

/-- Toggling a `1`-bit at position `b` decreases `bitWeight` by `1`. -/
theorem bitWeight_xor_two_pow_of_testBit {x b : ℕ} (hx : x.testBit b = true) :
    bitWeight (x ^^^ 2 ^ b) + 1 = bitWeight x := by
  induction b generalizing x with
  | zero =>
    rw [Nat.pow_zero]
    have hx0 : x.bodd = true := hx
    have hodd : Odd x := Nat.odd_iff.mpr (by simpa [hx0] using Nat.mod_two_of_bodd x)
    have hmod : x % 2 = 1 := Nat.odd_iff.mp hodd
    rw [Nat.xor_one_of_odd hodd]; obtain ⟨q, hq⟩ : ∃ q, x = 2 * q + 1 := ⟨x / 2, by omega⟩
    subst hq; simp
  | succ b ih =>
    have hxb : (x / 2).testBit b = true := by rwa [← testBit_succ_eq_div_two]
    have hpow : (2 : ℕ) ^ (b + 1) = Nat.bit false (2 ^ b) := by
      rw [Nat.bit_false, Nat.pow_succ, Nat.mul_comm]
    conv_lhs => rw [(Nat.bit_bodd_div2 x).symm, hpow, Nat.xor_bit]
    rw [Bool.bne_false, Nat.div2_val]; have hstep := ih hxb
    have hbit : ∀ (c : Bool) (m : ℕ),
        bitWeight (Nat.bit c m) = (if c then 1 else 0) + bitWeight m := by
      intro c m; cases c
      · rw [Nat.bit_false, bitWeight_two_mul]; simp
      · rw [Nat.bit_true, bitWeight_two_mul_add_one]; simp [Nat.add_comm]
    rw [hbit, bitWeight_eq_bodd_add_div_two x]; omega

/-- Triangle inequality for `bitWeight` under bitwise XOR. -/
theorem bitWeight_xor_le (x y : ℕ) : bitWeight (x ^^^ y) ≤ bitWeight x + bitWeight y := by
  let k := max x y
  have hx : x < 2 ^ k := lt_of_le_of_lt (le_max_left x y) Nat.lt_two_pow_self
  have hy : y < 2 ^ k := lt_of_le_of_lt (le_max_right x y) Nat.lt_two_pow_self
  rw [bitWeight_eq_countP_range (xor_lt_two_pow hx hy), bitWeight_eq_countP_range hx,
    bitWeight_eq_countP_range hy]
  have hsub : ∀ l : List ℕ, l.countP (fun b => (x ^^^ y).testBit b) ≤
      l.countP (fun b => x.testBit b) + l.countP (fun b => y.testBit b) := by
    intro l; induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.countP_cons, List.countP_cons, List.countP_cons]
      have hstep : (if (x ^^^ y).testBit a = true then 1 else 0) ≤
          (if x.testBit a = true then 1 else 0) + (if y.testBit a = true then 1 else 0) := by
        rw [Nat.testBit_xor]; cases x.testBit a <;> cases y.testBit a <;> decide
      omega
  exact hsub (List.range k)

/-- Count of trailing zero bits in the binary expansion of `n` (returning `0` for `n = 0`). -/
def bitTrailingZeros : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then bitTrailingZeros ((n + 1) / 2) + 1 else 0
termination_by n => n

@[simp, grind =]
theorem bitTrailingZeros_zero : bitTrailingZeros 0 = 0 := by simp [bitTrailingZeros]

@[simp, grind =] theorem bitTrailingZeros_eq_zero_of_odd {n : ℕ} (hn : n % 2 = 1) :
    bitTrailingZeros n = 0 := by
  cases n with | zero => simp at hn | succ n => rw [bitTrailingZeros]; simp [hn]

/-- Recurrence for `bitTrailingZeros` on nonzero even numbers. -/
theorem bitTrailingZeros_eq_succ_div_two {n : ℕ} (hn : n ≠ 0) (he : n % 2 = 0) :
    bitTrailingZeros n = bitTrailingZeros (n / 2) + 1 := by
  cases n with | zero => exact absurd rfl hn | succ n => rw [bitTrailingZeros]; simp [he]

/-- For nonzero `n`, bit `bitTrailingZeros n` is set in `n`. -/
theorem testBit_bitTrailingZeros {n : ℕ} (hn : n ≠ 0) : n.testBit (bitTrailingZeros n) = true := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · rw [bitTrailingZeros_eq_succ_div_two hn he, testBit_succ_eq_div_two]
      exact ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) (by omega)
    · rw [bitTrailingZeros_eq_zero_of_odd ho, testBit_zero_eq_decide]; simp [ho]

/-- Every bit strictly below `bitTrailingZeros n` is `false`. -/
theorem testBit_lt_bitTrailingZeros {n b : ℕ} (hb : b < bitTrailingZeros n) :
    n.testBit b = false := by
  induction n using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp at hb
    · rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · rw [bitTrailingZeros_eq_succ_div_two hn he] at hb
        cases b with
        | zero => rw [testBit_zero_eq_decide]; simp [he]
        | succ b =>
          rw [testBit_succ_eq_div_two]
          exact ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) (by omega)
      · rw [bitTrailingZeros_eq_zero_of_odd ho] at hb; omega

/-- Uniqueness of `bitTrailingZeros n` as the least set bit of `n ≠ 0`. -/
theorem bitTrailingZeros_unique {n t : ℕ} (hn : n ≠ 0) (ht : n.testBit t = true)
    (hlo : ∀ b < t, n.testBit b = false) : bitTrailingZeros n = t := by
  rcases lt_trichotomy (bitTrailingZeros n) t with hlt | heq | hgt
  · have := hlo (bitTrailingZeros n) hlt; rw [testBit_bitTrailingZeros hn] at this; cases this
  · exact heq
  · have := testBit_lt_bitTrailingZeros hgt; rw [ht] at this; cases this

/-- For `0 < n < 2 ^ k`, `bitTrailingZeros n < k`. -/
theorem bitTrailingZeros_lt_of_lt_two_pow {k n : ℕ} (hn0 : n ≠ 0) (hnk : n < 2 ^ k) :
    bitTrailingZeros n < k := by
  by_contra hge
  have hfalse : n.testBit (bitTrailingZeros n) = false := Nat.testBit_eq_false_of_lt
    (lt_of_lt_of_le hnk (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)))
  rw [testBit_bitTrailingZeros hn0] at hfalse; cases hfalse

@[simp, grind =] theorem bitTrailingZeros_two_pow (k : ℕ) : bitTrailingZeros (2 ^ k) = k := by
  refine bitTrailingZeros_unique (Nat.two_pow_pos k).ne' (by simp) fun b hb => ?_
  simp [Nat.testBit_two_pow]; omega

/-- `2 ^ bitTrailingZeros n ∣ n`. -/
theorem two_pow_bitTrailingZeros_dvd (n : ℕ) : 2 ^ bitTrailingZeros n ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · exact dvd_zero _
    · rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · rw [bitTrailingZeros_eq_succ_div_two hn he, Nat.pow_succ']
        have hdvd := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
        have hmul : n = 2 * (n / 2) := by omega
        nth_rw 2 [hmul]; exact Nat.mul_dvd_mul_left 2 hdvd
      · rw [bitTrailingZeros_eq_zero_of_odd ho, Nat.pow_zero]; exact one_dvd _

/-- For `n ≠ 0`, `2 ^ (bitTrailingZeros n + 1)` does not divide `n`. -/
theorem not_two_pow_succ_bitTrailingZeros_dvd {n : ℕ} (hn : n ≠ 0) :
    ¬ 2 ^ (bitTrailingZeros n + 1) ∣ n := by
  intro ⟨q, hq⟩
  have hbit : n.testBit (bitTrailingZeros n) = false := by
    nth_rw 1 [hq]
    rw [Nat.pow_succ', mul_assoc, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.mul_left_comm, Nat.mul_div_right (2 * q) (Nat.two_pow_pos _)]
    simp [Nat.one_and_eq_mod_two]
  rw [testBit_bitTrailingZeros hn] at hbit; cases hbit

/-- Clearing the lowest set bit of `s ≥ 1` leaves a multiple of `2 ^ (bitTrailingZeros s + 1)`. -/
theorem dvd_sub_pow_bitTrailingZeros {s : ℕ} (hs : 1 ≤ s) :
    2 ^ (bitTrailingZeros s + 1) ∣ s - 2 ^ bitTrailingZeros s := by
  have hs0 : s ≠ 0 := by omega
  obtain ⟨q, hq⟩ := two_pow_bitTrailingZeros_dvd s
  have hqodd : q % 2 = 1 := by
    by_contra hne
    rcases Nat.dvd_of_mod_eq_zero (by omega : q % 2 = 0) with ⟨r, hr⟩
    exact not_two_pow_succ_bitTrailingZeros_dvd hs0
      ⟨r, by nth_rw 1 [hq]; rw [hr, Nat.pow_succ']; ring⟩
  obtain ⟨m, hm⟩ : ∃ m, q = 2 * m + 1 := ⟨q / 2, by omega⟩
  refine ⟨m, ?_⟩
  nth_rw 1 [hq]; rw [hm, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel, Nat.pow_succ']; ring

/-- Bit preservation and vanishing for multiples of `2 ^ (t + 1)` shifted by `2 ^ t`. -/
theorem testBit_eq_of_dvd_two_pow {u t b : ℕ} (hdvd : 2 ^ (t + 1) ∣ u) :
    (b ≤ t → u.testBit b = false) ∧ (t < b → (u + 2 ^ t).testBit b = u.testBit b) := by
  rcases hdvd with ⟨m, rfl⟩
  constructor
  · intro hbt
    have hps : 2 ^ (t + 1) = 2 ^ b * 2 ^ (t - b + 1) := by
      rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    rw [hps, mul_assoc, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.mul_div_right _ (Nat.two_pow_pos b), Nat.pow_succ, Nat.mul_comm (2 ^ (t - b)) 2,
      mul_assoc]
    simp [Nat.one_and_eq_mod_two]
  · intro htb
    have hb_split : 2 ^ b = 2 ^ (t + 1) * 2 ^ (b - (t + 1)) := by
      rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have hlt1 : 2 ^ (t + 1) * (m % 2 ^ (b - (t + 1))) + 2 ^ t < 2 ^ b := by
      have hmlt : m % 2 ^ (b - (t + 1)) + 1 ≤ 2 ^ (b - (t + 1)) := Nat.mod_lt m (Nat.two_pow_pos _)
      have h2t : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t)
      calc 2 ^ (t + 1) * (m % 2 ^ (b - (t + 1))) + 2 ^ t
          < 2 ^ (t + 1) * (m % 2 ^ (b - (t + 1))) + 2 ^ (t + 1) := by omega
        _ = 2 ^ (t + 1) * (m % 2 ^ (b - (t + 1)) + 1) := by ring
        _ ≤ 2 ^ (t + 1) * 2 ^ (b - (t + 1)) := Nat.mul_le_mul_left _ hmlt
        _ = 2 ^ b := hb_split.symm
    have hlt2 : 2 ^ (t + 1) * (m % 2 ^ (b - (t + 1))) < 2 ^ b := by
      have : 0 < 2 ^ t := Nat.two_pow_pos t; omega
    have hexp : 2 ^ (t + 1) * m =
        2 ^ b * (m / 2 ^ (b - (t + 1))) + 2 ^ (t + 1) * (m % 2 ^ (b - (t + 1))) := by
      conv_lhs => rw [← Nat.div_add_mod m (2 ^ (b - (t + 1)))]
      rw [Nat.mul_add, ← mul_assoc, ← hb_split]
    have hdiv_eq : (2 ^ (t + 1) * m + 2 ^ t) / 2 ^ b = 2 ^ (t + 1) * m / 2 ^ b := by
      rw [hexp, add_assoc, Nat.mul_add_div (Nat.two_pow_pos b),
        Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv_eq]

end BitHelpers

/-! ### 3. Section 5.3: Provisional Buffer Dimensions `T_1, ..., T_k` -/

section ProvisionalBuffers

/-- Number of provisional matrix sets `T = ⌊log₂(m_n)⌋ - 1`. -/
def numProvisionalSets (m : ℕ) : ℕ := Nat.log 2 m - 1

/-- Definitional formula for `numProvisionalSets`. -/
theorem numProvisionalSets_def (m : ℕ) : numProvisionalSets m = Nat.log 2 m - 1 := rfl

/-- Equality `numProvisionalSets m = Nat.log 2 (numBlocks m)`. -/
theorem numProvisionalSets_eq_log_numBlocks (m : ℕ) :
    numProvisionalSets m = Nat.log 2 (numBlocks m) := by
  rw [numProvisionalSets_def, numBlocks_def, Nat.log_pow (by decide)]

/-- Block-dimension specification for a provisional buffer set `T_l` (`1 ≤ l ≤ k`). -/
structure ProvisionalSpec where
  /-- Number of independent `2^l × 2^l` subproblems stored at level `l`. -/
  numSubproblems : ℕ
  /-- Block order `2^(l - 1)` of each quadrant `A^l, B^l, C^l, D^l`. -/
  subproblemOrder : ℕ
  /-- Parent block order `2^l` of each combined subproblem `X^l`. -/
  parentOrder : ℕ
  /-- Total number of block rows `2^(k - 1)` in provisional buffers `L` and `R`. -/
  lrBlockRows : ℕ
  /-- Total number of block rows `2^k` in provisional Schur buffer `S`. -/
  sBlockRows : ℕ
  /-- Number of block columns `2^(l - 1)` in provisional buffers `L`, `R`, and `S`. -/
  blockCols : ℕ
  deriving DecidableEq, Repr

/-- Buffer dimension specification of provisional matrix set `T_l` for `2^k` diagonal blocks. -/
def provisionalSpec (k l : ℕ) : ProvisionalSpec where
  numSubproblems := 2 ^ (k - l); subproblemOrder := 2 ^ (l - 1); parentOrder := 2 ^ l
  lrBlockRows := 2 ^ (k - 1); sBlockRows := 2 ^ k; blockCols := 2 ^ (l - 1)

/-- Definitional formula for `provisionalSpec`. -/
theorem provisionalSpec_def (k l : ℕ) :
    provisionalSpec k l =
      ⟨2 ^ (k - l), 2 ^ (l - 1), 2 ^ l, 2 ^ (k - 1), 2 ^ k, 2 ^ (l - 1)⟩ := rfl

/-- Total number of block rows in provisional matrices `L, R` at level `1 ≤ l ≤ k`. -/
theorem provisionalSpec_lrBlockRows {k l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k) :
    (provisionalSpec k l).numSubproblems * (provisionalSpec k l).subproblemOrder =
      (provisionalSpec k l).lrBlockRows := by
  dsimp [provisionalSpec]; rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)

/-- Total number of block rows in provisional Schur matrix `S` at level `1 ≤ l ≤ k`. -/
theorem provisionalSpec_sBlockRows {k l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k) :
    2 * (provisionalSpec k l).numSubproblems * (provisionalSpec k l).subproblemOrder =
      (provisionalSpec k l).sBlockRows := by
  dsimp [provisionalSpec]; rw [mul_assoc, ← Nat.pow_add, Nat.mul_comm 2, ← Nat.pow_succ]
  exact congrArg (2 ^ ·) (by omega)

end ProvisionalBuffers

/-! ### 4. Sections 5.2 and 5.5: Heterogeneous Block Matrices & Fox Compatibility -/

section HeterogeneousFox

/-- Flattened matrix indexed by heterogeneous row and column block sizes. -/
abbrev BlockMatrix {p q : ℕ} (rowSizes : Fin p → ℕ) (colSizes : Fin q → ℕ) (R : Type*) : Type _ :=
  Matrix (BlockIndex rowSizes) (BlockIndex colSizes) R

/-- Two-dimensional grid of heterogeneously sized submatrices. -/
abbrev BlockGrid {p q : ℕ} (rowSizes : Fin p → ℕ) (colSizes : Fin q → ℕ) (R : Type*) : Type _ :=
  ∀ (i : Fin p) (j : Fin q), Matrix (Fin (rowSizes i)) (Fin (colSizes j)) R

/-- Canonical equivalence between a `BlockGrid` and a flattened `BlockMatrix`. -/
def blockGridEquiv {p q : ℕ} {rowSizes : Fin p → ℕ} {colSizes : Fin q → ℕ} {R : Type*} :
    BlockGrid rowSizes colSizes R ≃ BlockMatrix rowSizes colSizes R where
  toFun G := Matrix.of fun ⟨i, r⟩ ⟨j, c⟩ => G i j r c
  invFun M i j := Matrix.of fun r c => M ⟨i, r⟩ ⟨j, c⟩
  left_inv G := by ext i j r c; rfl
  right_inv M := by ext ⟨i, r⟩ ⟨j, c⟩; rfl

@[simp, grind =] theorem blockGridEquiv_apply {p q : ℕ} {rowSizes : Fin p → ℕ}
    {colSizes : Fin q → ℕ} {R : Type*} (G : BlockGrid rowSizes colSizes R) (i : Fin p)
    (r : Fin (rowSizes i)) (j : Fin q) (c : Fin (colSizes j)) :
    blockGridEquiv G ⟨i, r⟩ ⟨j, c⟩ = G i j r c := rfl

@[simp, grind =] theorem blockGridEquiv_symm_apply {p q : ℕ} {rowSizes : Fin p → ℕ}
    {colSizes : Fin q → ℕ} {R : Type*} (M : BlockMatrix rowSizes colSizes R) (i : Fin p)
    (j : Fin q) (r : Fin (rowSizes i)) (c : Fin (colSizes j)) :
    blockGridEquiv.symm M i j r c = M ⟨i, r⟩ ⟨j, c⟩ := rfl

/-- Heterogeneous blockwise matrix product for Fox's block multiplication. -/
def blockGridMul {p s q : ℕ} {rowSizes : Fin p → ℕ} {innerSizes : Fin s → ℕ}
    {colSizes : Fin q → ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (X : BlockGrid rowSizes innerSizes R) (Y : BlockGrid innerSizes colSizes R) :
    BlockGrid rowSizes colSizes R := fun i j => ∑ t : Fin s, X i t * Y t j

/-- Definitional formula for `blockGridMul`. -/
theorem blockGridMul_def {p s q : ℕ} {rowSizes : Fin p → ℕ} {innerSizes : Fin s → ℕ}
    {colSizes : Fin q → ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (X : BlockGrid rowSizes innerSizes R) (Y : BlockGrid innerSizes colSizes R)
    (i : Fin p) (j : Fin q) : blockGridMul X Y i j = ∑ t : Fin s, X i t * Y t j := rfl

/-- Compatibility of `blockGridMul` with flattened matrix multiplication. -/
@[simp, grind =] theorem blockGridEquiv_blockGridMul {p s q : ℕ} {rowSizes : Fin p → ℕ}
    {innerSizes : Fin s → ℕ} {colSizes : Fin q → ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (X : BlockGrid rowSizes innerSizes R) (Y : BlockGrid innerSizes colSizes R) :
    blockGridEquiv (blockGridMul X Y) = blockGridEquiv X * blockGridEquiv Y := by
  ext ⟨i, r⟩ ⟨j, c⟩
  simp only [blockGridEquiv_apply, blockGridMul_def, Matrix.sum_apply, Matrix.mul_apply]
  rw [Fintype.sum_sigma]; rfl

private theorem quadrantIdx_lt {k j : ℕ} (hj : j < k) (q : ℕ) (hq : q < 2 ^ (k - j - 1) * 2)
    {r : ℕ} (hr : r < 2 ^ j) : q * 2 ^ j + r < 2 ^ k := by
  have hpow : 2 ^ (k - j - 1) * 2 * 2 ^ j = 2 ^ k := by
    rw [mul_assoc, mul_comm 2 (2 ^ j), ← Nat.pow_succ, ← Nat.pow_add]
    exact congrArg (2 ^ ·) (by omega)
  calc q * 2 ^ j + r < q * 2 ^ j + 2 ^ j := Nat.add_lt_add_left hr _
    _ = (q + 1) * 2 ^ j := by ring
    _ ≤ (2 ^ (k - j - 1) * 2) * 2 ^ j := Nat.mul_le_mul_right _ hq
    _ = 2 ^ k := hpow

/-- Upper-left quadrant block index `2 * l * 2^j + r` in `Fin (2^k)` for level `j < k`. -/
def quadrantIdxA (k j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1))) (r : Fin (2 ^ j)) :
    Fin (2 ^ k) :=
  ⟨(2 * l.val) * 2 ^ j + r.val, by exact quadrantIdx_lt hj (2 * l.val) (by omega) r.isLt⟩

/-- Lower-right quadrant block index `(2 * l + 1) * 2^j + r` in `Fin (2^k)` for level `j < k`. -/
def quadrantIdxD (k j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1))) (r : Fin (2 ^ j)) :
    Fin (2 ^ k) :=
  ⟨(2 * l.val + 1) * 2 ^ j + r.val, by exact quadrantIdx_lt hj (2 * l.val + 1) (by omega) r.isLt⟩

@[simp, grind =] theorem quadrantIdxA_val (k j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1)))
    (r : Fin (2 ^ j)) : (quadrantIdxA k j hj l r).val = (2 * l.val) * 2 ^ j + r.val := rfl

@[simp, grind =] theorem quadrantIdxD_val (k j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1)))
    (r : Fin (2 ^ j)) : (quadrantIdxD k j hj l r).val = (2 * l.val + 1) * 2 ^ j + r.val := rfl

private theorem mul_two_pow_add_div {j q r : ℕ} (hr : r < 2 ^ j) :
    (q * 2 ^ j + r) / 2 ^ j = q := by
  rw [Nat.mul_comm q, Nat.mul_add_div (Nat.two_pow_pos j), Nat.div_eq_of_lt hr, Nat.add_zero]

/-- Injectivity of `quadrantIdxA`. -/
theorem quadrantIdxA_inj {k j : ℕ} (hj : j < k) {l₁ l₂ : Fin (2 ^ (k - j - 1))}
    {r₁ r₂ : Fin (2 ^ j)} (h : quadrantIdxA k j hj l₁ r₁ = quadrantIdxA k j hj l₂ r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  have hv := congrArg Fin.val h; dsimp [quadrantIdxA] at hv
  have hl : l₁.val = l₂.val := by
    have := congrArg (· / 2 ^ j) hv
    rw [mul_two_pow_add_div r₁.isLt, mul_two_pow_add_div r₂.isLt] at this; omega
  exact ⟨Fin.ext hl, Fin.ext (by rw [hl] at hv; omega)⟩

/-- Injectivity of `quadrantIdxD`. -/
theorem quadrantIdxD_inj {k j : ℕ} (hj : j < k) {l₁ l₂ : Fin (2 ^ (k - j - 1))}
    {r₁ r₂ : Fin (2 ^ j)} (h : quadrantIdxD k j hj l₁ r₁ = quadrantIdxD k j hj l₂ r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  have hv := congrArg Fin.val h; dsimp [quadrantIdxD] at hv
  have hl : l₁.val = l₂.val := by
    have := congrArg (· / 2 ^ j) hv
    rw [mul_two_pow_add_div r₁.isLt, mul_two_pow_add_div r₂.isLt] at this; omega
  exact ⟨Fin.ext hl, Fin.ext (by rw [hl] at hv; omega)⟩

/-- Disjointness of `quadrantIdxA` and `quadrantIdxD`. -/
theorem quadrantIdxA_ne_quadrantIdxD {k j : ℕ} (hj : j < k) (l₁ l₂ : Fin (2 ^ (k - j - 1)))
    (r₁ r₂ : Fin (2 ^ j)) : quadrantIdxA k j hj l₁ r₁ ≠ quadrantIdxD k j hj l₂ r₂ := by
  intro h; have hv := congrArg Fin.val h; dsimp [quadrantIdxA, quadrantIdxD] at hv
  have := congrArg (· / 2 ^ j) hv
  rw [mul_two_pow_add_div r₁.isLt, mul_two_pow_add_div r₂.isLt] at this; omega

/-- Exact dyadic partition equivalence `Fin (2^(k-j-1)) × Fin 2 × Fin (2^j) ≃ Fin (2^k)`. -/
def quadrantPartitionEquiv (k j : ℕ) (hj : j < k) :
    Fin (2 ^ (k - j - 1)) × Fin 2 × Fin (2 ^ j) ≃ Fin (2 ^ k) where
  toFun p :=
    if p.2.1.val = 0 then quadrantIdxA k j hj p.1 p.2.2 else quadrantIdxD k j hj p.1 p.2.2
  invFun i :=
    let q := i.val / 2 ^ j
    let r : Fin (2 ^ j) := ⟨i.val % 2 ^ j, Nat.mod_lt _ (Nat.two_pow_pos j)⟩
    let l : Fin (2 ^ (k - j - 1)) := ⟨q / 2, by
      have hq : q < 2 ^ (k - j) := by
        dsimp [q]; rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j), ← Nat.pow_add,
          Nat.sub_add_cancel hj.le]; exact i.isLt
      rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]
      rwa [show (k - j - 1).succ = k - j by omega]⟩
    (l, ⟨q % 2, Nat.mod_lt _ (by decide)⟩, r)
  left_inv := by
    rintro ⟨l, ⟨b, hb⟩, r⟩; dsimp only
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · simp only [ite_true]; ext <;> dsimp [quadrantIdxA] <;>
        first | (rw [mul_two_pow_add_div r.isLt]; omega) |
          (rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt])
    · simp only [one_ne_zero, ite_false]; ext <;> dsimp [quadrantIdxD] <;>
        first | (rw [mul_two_pow_add_div r.isLt]; omega) |
          (rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt])
  right_inv i := by
    dsimp only
    rcases Nat.mod_two_eq_zero_or_one (i.val / 2 ^ j) with he | ho
    · simp only [he, ite_true]; ext; dsimp [quadrantIdxA]
      rw [show 2 * (i.val / 2 ^ j / 2) = i.val / 2 ^ j by omega, mul_comm (i.val / 2 ^ j)]
      exact Nat.div_add_mod i.val (2 ^ j)
    · simp only [ho, one_ne_zero, ite_false]; ext; dsimp [quadrantIdxD]
      rw [show 2 * (i.val / 2 ^ j / 2) + 1 = i.val / 2 ^ j by omega, mul_comm (i.val / 2 ^ j)]
      exact Nat.div_add_mod i.val (2 ^ j)

@[simp, grind =] theorem quadrantPartitionEquiv_zero (k j : ℕ) (hj : j < k)
    (l : Fin (2 ^ (k - j - 1))) (r : Fin (2 ^ j)) :
    quadrantPartitionEquiv k j hj (l, 0, r) = quadrantIdxA k j hj l r := rfl

@[simp, grind =] theorem quadrantPartitionEquiv_one (k j : ℕ) (hj : j < k)
    (l : Fin (2 ^ (k - j - 1))) (r : Fin (2 ^ j)) :
    quadrantPartitionEquiv k j hj (l, 1, r) = quadrantIdxD k j hj l r := rfl

/-- Provisional buffer block-partition equivalence `Fin (2^(k-l)) × Fin 2 × Fin (2^(l-1)) ≃
Fin (2^k)` for `1 ≤ l ≤ k`. -/
def provisionalSpec_block_partition (k l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ k) :
    Fin (2 ^ (k - l)) × Fin 2 × Fin (2 ^ (l - 1)) ≃ Fin (2 ^ k) := by
  have hl_lt : l - 1 < k := by omega
  have hidx : 2 ^ (k - l) = 2 ^ (k - (l - 1) - 1) := congrArg (2 ^ ·) (by omega)
  exact (Equiv.prodCongr (finCongr hidx) (Equiv.refl _)).trans
    (quadrantPartitionEquiv k (l - 1) hl_lt)

/-- Witness that unscaled quadrant offsets `l * 2^j` and `(l + 1) * 2^j` collide. -/
theorem naiveQuadrantOffset_overlap :
    let naiveA (j l r : ℕ) := l * 2 ^ j + r
    let naiveD (j l r : ℕ) := (l + 1) * 2 ^ j + r
    naiveD 0 0 0 = naiveA 0 1 0 := by decide

/-- Block order profile for the upper-left quadrant `A^l` at level `j` and subproblem `l`. -/
def sizesA {k : ℕ} (sizes : Fin (2 ^ k) → ℕ) (j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1))) :
    Fin (2 ^ j) → ℕ := sizes ∘ quadrantIdxA k j hj l

/-- Block order profile for the lower-right quadrant `D^l` at level `j` and subproblem `l`. -/
def sizesD {k : ℕ} (sizes : Fin (2 ^ k) → ℕ) (j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1))) :
    Fin (2 ^ j) → ℕ := sizes ∘ quadrantIdxD k j hj l

/-- Upper-left `A^l` subblock extracted from `M`. -/
def subblockA {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} (M : BlockMatrix sizes sizes R)
    (j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1))) :
    BlockMatrix (sizesA sizes j hj l) (sizesA sizes j hj l) R :=
  M.submatrix (fun ⟨r, hr⟩ => ⟨quadrantIdxA k j hj l r, hr⟩)
    (fun ⟨c, hc⟩ => ⟨quadrantIdxA k j hj l c, hc⟩)

/-- Upper-right `B^l` subblock extracted from `M`. -/
def subblockB {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} (M : BlockMatrix sizes sizes R)
    (j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1))) :
    BlockMatrix (sizesA sizes j hj l) (sizesD sizes j hj l) R :=
  M.submatrix (fun ⟨r, hr⟩ => ⟨quadrantIdxA k j hj l r, hr⟩)
    (fun ⟨c, hc⟩ => ⟨quadrantIdxD k j hj l c, hc⟩)

/-- Lower-left `C^l` subblock extracted from `M`. -/
def subblockC {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} (M : BlockMatrix sizes sizes R)
    (j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1))) :
    BlockMatrix (sizesD sizes j hj l) (sizesA sizes j hj l) R :=
  M.submatrix (fun ⟨r, hr⟩ => ⟨quadrantIdxD k j hj l r, hr⟩)
    (fun ⟨c, hc⟩ => ⟨quadrantIdxA k j hj l c, hc⟩)

/-- Lower-right `D^l` subblock extracted from `M`. -/
def subblockD {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} (M : BlockMatrix sizes sizes R)
    (j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1))) :
    BlockMatrix (sizesD sizes j hj l) (sizesD sizes j hj l) R :=
  M.submatrix (fun ⟨r, hr⟩ => ⟨quadrantIdxD k j hj l r, hr⟩)
    (fun ⟨c, hc⟩ => ⟨quadrantIdxD k j hj l c, hc⟩)

@[simp, grind =] theorem subblockA_apply {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*}
    (M : BlockMatrix sizes sizes R) (j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1)))
    (r c : Fin (2 ^ j)) (hr : Fin (sizesA sizes j hj l r))
    (hc : Fin (sizesA sizes j hj l c)) :
    subblockA M j hj l ⟨r, hr⟩ ⟨c, hc⟩ =
      M ⟨quadrantIdxA k j hj l r, hr⟩ ⟨quadrantIdxA k j hj l c, hc⟩ := rfl

@[simp, grind =] theorem subblockB_apply {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*}
    (M : BlockMatrix sizes sizes R) (j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1)))
    (r c : Fin (2 ^ j)) (hr : Fin (sizesA sizes j hj l r))
    (hc : Fin (sizesD sizes j hj l c)) :
    subblockB M j hj l ⟨r, hr⟩ ⟨c, hc⟩ =
      M ⟨quadrantIdxA k j hj l r, hr⟩ ⟨quadrantIdxD k j hj l c, hc⟩ := rfl

@[simp, grind =] theorem subblockC_apply {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*}
    (M : BlockMatrix sizes sizes R) (j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1)))
    (r c : Fin (2 ^ j)) (hr : Fin (sizesD sizes j hj l r))
    (hc : Fin (sizesA sizes j hj l c)) :
    subblockC M j hj l ⟨r, hr⟩ ⟨c, hc⟩ =
      M ⟨quadrantIdxD k j hj l r, hr⟩ ⟨quadrantIdxA k j hj l c, hc⟩ := rfl

@[simp, grind =] theorem subblockD_apply {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*}
    (M : BlockMatrix sizes sizes R) (j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1)))
    (r c : Fin (2 ^ j)) (hr : Fin (sizesD sizes j hj l r))
    (hc : Fin (sizesD sizes j hj l c)) :
    subblockD M j hj l ⟨r, hr⟩ ⟨c, hc⟩ =
      M ⟨quadrantIdxD k j hj l r, hr⟩ ⟨quadrantIdxD k j hj l c, hc⟩ := rfl

/-- Combined `2 × 2` block matrix `X^l` built from `subblockA`, `subblockB`, `subblockC`,
and `subblockD`. -/
def subblockX {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} (M : BlockMatrix sizes sizes R)
    (j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1))) :
    Matrix (BlockIndex (sizesA sizes j hj l) ⊕ BlockIndex (sizesD sizes j hj l))
      (BlockIndex (sizesA sizes j hj l) ⊕ BlockIndex (sizesD sizes j hj l)) R :=
  Matrix.fromBlocks (subblockA M j hj l) (subblockB M j hj l)
    (subblockC M j hj l) (subblockD M j hj l)

theorem subblockX_def {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*}
    (M : BlockMatrix sizes sizes R) (j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1))) :
    subblockX M j hj l = Matrix.fromBlocks (subblockA M j hj l) (subblockB M j hj l)
      (subblockC M j hj l) (subblockD M j hj l) := rfl

/-- Heterogeneous blockwise multiplication compatibility for `\rightarrow`: `(-A⁻¹) * B`. -/
theorem fox_rightArrow_mul_eq {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [Ring R]
    (j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1)))
    (A_inv : BlockMatrix (sizesA sizes j hj l) (sizesA sizes j hj l) R)
    (B : BlockMatrix (sizesA sizes j hj l) (sizesD sizes j hj l) R) : (-A_inv) * B =
      blockGridEquiv (blockGridMul (blockGridEquiv.symm (-A_inv)) (blockGridEquiv.symm B)) := by
  rw [blockGridEquiv_blockGridMul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Heterogeneous blockwise multiplication compatibility for `\leftarrow`: `(-D⁻¹) * C`. -/
theorem fox_leftArrow_mul_eq {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [Ring R]
    (j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1)))
    (D_inv : BlockMatrix (sizesD sizes j hj l) (sizesD sizes j hj l) R)
    (C : BlockMatrix (sizesD sizes j hj l) (sizesA sizes j hj l) R) : (-D_inv) * C =
      blockGridEquiv (blockGridMul (blockGridEquiv.symm (-D_inv)) (blockGridEquiv.symm C)) := by
  rw [blockGridEquiv_blockGridMul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Heterogeneous blockwise multiplication compatibility for Schur complement `A + B * L`. -/
theorem fox_schurD_eq {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [Ring R]
    (j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1)))
    (A : BlockMatrix (sizesA sizes j hj l) (sizesA sizes j hj l) R)
    (B : BlockMatrix (sizesA sizes j hj l) (sizesD sizes j hj l) R)
    (L : BlockMatrix (sizesD sizes j hj l) (sizesA sizes j hj l) R) : A + B * L =
      A + blockGridEquiv (blockGridMul (blockGridEquiv.symm B) (blockGridEquiv.symm L)) := by
  rw [blockGridEquiv_blockGridMul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Heterogeneous blockwise multiplication compatibility for Schur complement `D + C * R`. -/
theorem fox_schurA_eq {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [Ring R]
    (j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1)))
    (D : BlockMatrix (sizesD sizes j hj l) (sizesD sizes j hj l) R)
    (C : BlockMatrix (sizesD sizes j hj l) (sizesA sizes j hj l) R)
    (Rblk : BlockMatrix (sizesA sizes j hj l) (sizesD sizes j hj l) R) : D + C * Rblk =
      D + blockGridEquiv (blockGridMul (blockGridEquiv.symm C) (blockGridEquiv.symm Rblk)) := by
  rw [blockGridEquiv_blockGridMul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Heterogeneous blockwise multiplication compatibility for `\uparrow`: `R * SA⁻¹`. -/
theorem fox_upArrow_mul_eq {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [Ring R]
    (j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1)))
    (Rblk : BlockMatrix (sizesA sizes j hj l) (sizesD sizes j hj l) R)
    (SA_inv : BlockMatrix (sizesD sizes j hj l) (sizesD sizes j hj l) R) : Rblk * SA_inv =
      blockGridEquiv (blockGridMul (blockGridEquiv.symm Rblk) (blockGridEquiv.symm SA_inv)) := by
  rw [blockGridEquiv_blockGridMul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Heterogeneous blockwise multiplication compatibility for `\downarrow`: `L * SD⁻¹`. -/
theorem fox_downArrow_mul_eq {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [Ring R]
    (j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1)))
    (L : BlockMatrix (sizesD sizes j hj l) (sizesA sizes j hj l) R)
    (SD_inv : BlockMatrix (sizesA sizes j hj l) (sizesA sizes j hj l) R) : L * SD_inv =
      blockGridEquiv (blockGridMul (blockGridEquiv.symm L) (blockGridEquiv.symm SD_inv)) := by
  rw [blockGridEquiv_blockGridMul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end HeterogeneousFox

end Papers.arxiv_2305_11103
