module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashif Ishaq, Khwaja Ahmad Hassan, Yahya
   Tauqeer Bhatti, "Dynamic S-BOX using Chaotic Map for VPN Data Security", arXiv:2310.05940,
   https://arxiv.org/abs/2310.05940. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05940.SBoxMetrics

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure-GMP SWAR FWHT, Packed-Table, and DDT Engines (`arXiv:2310.05940`)

Provides `O(log N)`-depth, pure-`Nat` GMP-primitive, formally verified evaluation engines under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`, zero `native_decide`) for
concrete 8×8 S-box verification in `Papers.arxiv_2310_05940.ProposedSBox`:

- **Divide-and-conquer range operators (`allPow2`, `countPow2`, `sumPow2`)**: check universal
  predicates, count witnesses, and sum values across `[lo, lo + 2 ^ k)` in recursion depth `k`.
- **Base-`256` and base-`4096` packed tables (`packGrid8`, `getByte`, `packGrid12`)**: pack
  16×16 lookup tables into a single `ℕ` with `O(1)` GMP division/modulo lookup (`getByte`) and
  zero exponents exceeding Lean's `256` evaluation threshold.
- **SWAR Fast Walsh-Hadamard Transform (`swarFWHTMax`)**: decimation-in-frequency Walsh-Hadamard
  butterfly over 12-bit packed lanes using only kernel-primitive `Nat` arithmetic, proved exact via
  `swarFWHTMax_eq_walshMax` and `swarFWHTMax_eq_sup_nonzero`.
- **Half-pair SWAR DDT engine (`ddtRowMaxNat`)**: accumulates output-difference histograms into
  256 12-bit lanes over unordered pairs `{x, x ⊕ dx}` and extracts the exact row maximum via
  `ddtRowMax_eq_ddtRowMaxNat`.
-/

public section

namespace Papers.arxiv_2310_05940

open Cslib Cslib.BitString Finset

/-! ### Depth-Logarithmic Divide-and-Conquer Range Operators -/

/-- Binary divide-and-conquer universal checker for `p` on `[lo, lo + 2 ^ k)`
(recursion depth `k`). -/
@[expose] def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, p => p lo
  | k + 1, lo, p => allPow2 k lo p && allPow2 k (Nat.add lo (Nat.pow 2 k)) p

/-- Soundness of `allPow2`: if `allPow2 k lo p = true`, then `p i = true` for all
`i ∈ [lo, lo + 2 ^ k)`. -/
theorem allPow2_eq_true {k lo : ℕ} {p : ℕ → Bool} (h : allPow2 k lo p = true) :
    ∀ i, lo ≤ i → i < lo + 2 ^ k → p i = true := by
  induction k generalizing lo with
  | zero =>
    intro i hlo hhi
    have hi : i = lo := by omega
    subst hi
    exact h
  | succ m ih =>
    simp only [allPow2, Bool.and_eq_true] at h
    intro i hlo hhi
    by_cases hmid : i < lo + 2 ^ m
    · exact ih h.1 i hlo hmid
    · have hge : lo + 2 ^ m ≤ i := Nat.le_of_not_lt hmid
      have hhi' : i < lo + 2 ^ m + 2 ^ m := by rw [pow_succ] at hhi; omega
      exact ih h.2 i hge hhi'

private def finSumPow2Equiv (m : ℕ) : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) where
  toFun := Sum.elim
    (fun j ↦ ⟨j.val, by have := j.isLt; rw [pow_succ]; omega⟩)
    (fun j ↦ ⟨2 ^ m + j.val, by have := j.isLt; rw [pow_succ]; omega⟩)
  invFun := fun i ↦
    if h : i.val < 2 ^ m then Sum.inl ⟨i.val, h⟩
    else Sum.inr ⟨i.val - 2 ^ m, by
      have hi : i.val < 2 ^ (m + 1) := i.isLt
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
      omega⟩
  left_inv := fun s ↦ by
    cases s with
    | inl j => simp [j.isLt]
    | inr j =>
      have hnot : ¬ 2 ^ m + j.val < 2 ^ m := by omega
      simp [hnot]
  right_inv := fun i ↦ by
    by_cases h : i.val < 2 ^ m
    · simp [h]
    · simp only [h, ↓reduceDIte, Sum.elim_inr]
      apply Fin.ext
      dsimp only
      omega

/-- Binary divide-and-conquer counter of `i ∈ [lo, lo + 2 ^ k)` satisfying `p i = true`
(recursion depth `k`). -/
@[expose] def countPow2 : ℕ → ℕ → (ℕ → Bool) → ℕ
  | 0, lo, p => if p lo then 1 else 0
  | k + 1, lo, p => Nat.add (countPow2 k lo p) (countPow2 k (Nat.add lo (Nat.pow 2 k)) p)

/-- Soundness of `countPow2`: `countPow2 k lo p` equals the cardinality of
`{i : Fin (2 ^ k) | p (lo + i.val) = true}`. -/
theorem countPow2_eq_card (k lo : ℕ) (p : ℕ → Bool) :
    countPow2 k lo p = #{i : Fin (2 ^ k) | p (lo + i.val) = true} := by
  induction k generalizing lo with
  | zero =>
    simp only [countPow2]
    have huniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {0} := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      have hy : y.val < 1 := by simp
      exact Fin.ext (by omega)
    rw [Finset.card_filter, huniv, Finset.sum_singleton]
    simp
  | succ m ih =>
    change countPow2 m lo p + countPow2 m (lo + 2 ^ m) p = _
    rw [ih lo, ih (lo + 2 ^ m), Finset.card_filter, Finset.card_filter, Finset.card_filter]
    rw [← Fintype.sum_equiv (finSumPow2Equiv m) _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [finSumPow2Equiv, Equiv.coe_fn_mk, Sum.elim_inr]
    rw [Nat.add_assoc]
    rfl

/-- Binary divide-and-conquer sum of `f i` for `i ∈ [lo, lo + 2 ^ k)` (recursion depth `k`). -/
@[expose] def sumPow2 : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, lo, f => f lo
  | k + 1, lo, f => Nat.add (sumPow2 k lo f) (sumPow2 k (Nat.add lo (Nat.pow 2 k)) f)

/-- Soundness of `sumPow2`: `sumPow2 k lo f = ∑ i : Fin (2 ^ k), f (lo + i.val)`. -/
theorem sumPow2_eq_sum (k lo : ℕ) (f : ℕ → ℕ) :
    sumPow2 k lo f = ∑ i : Fin (2 ^ k), f (lo + i.val) := by
  induction k generalizing lo with
  | zero =>
    simp only [sumPow2]
    have huniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {0} := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      have hy : y.val < 1 := by simp
      exact Fin.ext (by omega)
    rw [huniv, Finset.sum_singleton]
    simp
  | succ m ih =>
    change sumPow2 m lo f + sumPow2 m (lo + 2 ^ m) f = _
    rw [ih lo, ih (lo + 2 ^ m)]
    rw [← Fintype.sum_equiv (finSumPow2Equiv m) _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [finSumPow2Equiv, Equiv.coe_fn_mk, Sum.elim_inr]
    rw [Nat.add_assoc]

/-! ### Pure-GMP Power Constants and Base-`B` Digit Lemmas -/

/-- `2 ^ 192` (`= 4096 ^ 16`), within Lean's 256-exponent evaluation threshold. -/
@[expose] def p192 : ℕ := Nat.pow 2 192

/-- `2 ^ 384` (`= 4096 ^ 32`), computed via squaring without exceeding the exponent threshold. -/
@[expose] def p384 : ℕ := Nat.mul p192 p192

/-- `2 ^ 768` (`= 4096 ^ 64`). -/
@[expose] def p768 : ℕ := Nat.mul p384 p384

/-- `2 ^ 1536` (`= 4096 ^ 128`). -/
@[expose] def p1536 : ℕ := Nat.mul p768 p768

/-- Constant-depth lookup of `4096 ^ (2 ^ k)` for `k < 8`. -/
@[expose] def powB12 : ℕ → ℕ
  | 0 => 4096
  | 1 => 16777216
  | 2 => Nat.pow 2 48
  | 3 => Nat.pow 2 96
  | 4 => p192
  | 5 => p384
  | 6 => p768
  | _ => p1536

/-- Constant-depth lookup of `∑_{i < 2^k} 4096 ^ i = (4096 ^ (2 ^ k) - 1) / 4095` for `k < 8`. -/
@[expose] def ones12 : ℕ → ℕ
  | 0 => 1
  | 1 => 4097
  | 2 => Nat.div (Nat.sub (Nat.pow 2 48) 1) 4095
  | 3 => Nat.div (Nat.sub (Nat.pow 2 96) 1) 4095
  | 4 => Nat.div (Nat.sub p192 1) 4095
  | 5 => Nat.div (Nat.sub p384 1) 4095
  | 6 => Nat.div (Nat.sub p768 1) 4095
  | _ => Nat.div (Nat.sub p1536 1) 4095

/-- Lookup of `4096 ^ (16 * q)` for `q < 16`. -/
@[expose] def p192Pow : ℕ → ℕ
  | 0 => 1
  | 1 => p192
  | 2 => p384
  | 3 => Nat.mul p384 p192
  | 4 => p768
  | 5 => Nat.mul p768 p192
  | 6 => Nat.mul p768 p384
  | 7 => Nat.mul (Nat.mul p768 p384) p192
  | 8 => p1536
  | 9 => Nat.mul p1536 p192
  | 10 => Nat.mul p1536 p384
  | 11 => Nat.mul (Nat.mul p1536 p384) p192
  | 12 => Nat.mul p1536 p768
  | 13 => Nat.mul (Nat.mul p1536 p768) p192
  | 14 => Nat.mul (Nat.mul p1536 p768) p384
  | _ => Nat.mul (Nat.mul (Nat.mul p1536 p768) p384) p192

/-- Constant-depth `4096 ^ e` for `e < 256` without exceeding Lean's exponent threshold. -/
@[expose] def pow4096 (e : ℕ) : ℕ :=
  Nat.mul (Nat.pow 2 (Nat.mul 12 (Nat.mod e 16))) (p192Pow (Nat.div e 16))

/-- `2 ^ 256` (`= 256 ^ 32`). -/
@[expose] def p256_32 : ℕ := Nat.pow 2 256

/-- `2 ^ 512` (`= 256 ^ 64`). -/
@[expose] def p256_64 : ℕ := Nat.mul p256_32 p256_32

/-- `2 ^ 1024` (`= 256 ^ 128`). -/
@[expose] def p256_128 : ℕ := Nat.mul p256_64 p256_64

/-- Lookup of `256 ^ (32 * q)` for `q < 8`. -/
@[expose] def p256Pow : ℕ → ℕ
  | 0 => 1
  | 1 => p256_32
  | 2 => p256_64
  | 3 => Nat.mul p256_64 p256_32
  | 4 => p256_128
  | 5 => Nat.mul p256_128 p256_32
  | 6 => Nat.mul p256_128 p256_64
  | _ => Nat.mul (Nat.mul p256_128 p256_64) p256_32

/-- Constant-depth `256 ^ k` for `k < 256` without exceeding Lean's exponent threshold. -/
@[expose] def pow256 (k : ℕ) : ℕ :=
  Nat.mul (Nat.pow 2 (Nat.mul 8 (Nat.mod k 32))) (p256Pow (Nat.div k 32))

/-- Direct-`Nat` maximum avoiding typeclass dispatch during kernel evaluation. -/
@[expose] def natMax (a b : ℕ) : ℕ :=
  if Nat.ble a b then b else a

private theorem natMax_eq (a b : ℕ) : natMax a b = max a b := by
  dsimp only [natMax]
  split_ifs with h
  · rw [Nat.ble_eq] at h
    exact (max_eq_right h).symm
  · rw [Nat.ble_eq] at h
    exact (max_eq_left (Nat.le_of_not_ge h)).symm

private theorem p192_eq : p192 = 4096 ^ 16 := by
  change 2 ^ 192 = (2 ^ 12) ^ 16
  rw [← pow_mul]

private theorem p384_eq : p384 = 4096 ^ 32 := by
  change p192 * p192 = 4096 ^ 32
  rw [p192_eq, ← pow_add]

private theorem p768_eq : p768 = 4096 ^ 64 := by
  change p384 * p384 = 4096 ^ 64
  rw [p384_eq, ← pow_add]

private theorem p1536_eq : p1536 = 4096 ^ 128 := by
  change p768 * p768 = 4096 ^ 128
  rw [p768_eq, ← pow_add]

/-- Exact value of `powB12 k` for `k < 8`. -/
theorem powB12_eq (k : ℕ) (hk : k < 8) : powB12 k = 4096 ^ (2 ^ k) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · change 2 ^ 48 = (2 ^ 12) ^ 4; rw [← pow_mul]
  · change 2 ^ 96 = (2 ^ 12) ^ 8; rw [← pow_mul]
  · exact p192_eq
  · exact p384_eq
  · exact p768_eq
  · exact p1536_eq

private theorem geom_sum_4096 (m : ℕ) :
    (4096 ^ m - 1) / 4095 = ∑ i ∈ Finset.range m, 4096 ^ i := by
  have hmul : (∑ i ∈ Finset.range m, 4096 ^ i) * 4095 + 1 = 4096 ^ m := by
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, add_mul, add_assoc, add_comm (4096 ^ r * 4095) 1, ← add_assoc, ih]
      rw [pow_succ]
      ring
  have hsub : 4096 ^ m - 1 = (∑ i ∈ Finset.range m, 4096 ^ i) * 4095 := by omega
  rw [hsub, Nat.mul_div_cancel _ (by norm_num)]

/-- Exact geometric-series identity for `ones12 k` (`k < 8`). -/
theorem ones12_eq (k : ℕ) (hk : k < 8) :
    ones12 k = ∑ i ∈ Finset.range (2 ^ k), 4096 ^ i := by
  rw [← geom_sum_4096]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · change (2 ^ 48 - 1) / 4095 = ((2 ^ 12) ^ 4 - 1) / 4095; rw [← pow_mul]
  · change (2 ^ 96 - 1) / 4095 = ((2 ^ 12) ^ 8 - 1) / 4095; rw [← pow_mul]
  · change (p192 - 1) / 4095 = _; rw [p192_eq]; rfl
  · change (p384 - 1) / 4095 = _; rw [p384_eq]; rfl
  · change (p768 - 1) / 4095 = _; rw [p768_eq]; rfl
  · change (p1536 - 1) / 4095 = _; rw [p1536_eq]; rfl

private theorem p192Pow_eq (q : ℕ) (hq : q < 16) : p192Pow q = 4096 ^ (16 * q) := by
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨
      q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact p192_eq
  · exact p384_eq
  · change p384 * p192 = _; rw [p384_eq, p192_eq, ← pow_add]
  · exact p768_eq
  · change p768 * p192 = _; rw [p768_eq, p192_eq, ← pow_add]
  · change p768 * p384 = _; rw [p768_eq, p384_eq, ← pow_add]
  · change p768 * p384 * p192 = _; rw [p768_eq, p384_eq, p192_eq, ← pow_add, ← pow_add]
  · exact p1536_eq
  · change p1536 * p192 = _; rw [p1536_eq, p192_eq, ← pow_add]
  · change p1536 * p384 = _; rw [p1536_eq, p384_eq, ← pow_add]
  · change p1536 * p384 * p192 = _; rw [p1536_eq, p384_eq, p192_eq, ← pow_add, ← pow_add]
  · change p1536 * p768 = _; rw [p1536_eq, p768_eq, ← pow_add]
  · change p1536 * p768 * p192 = _; rw [p1536_eq, p768_eq, p192_eq, ← pow_add, ← pow_add]
  · change p1536 * p768 * p384 = _; rw [p1536_eq, p768_eq, p384_eq, ← pow_add, ← pow_add]
  · change p1536 * p768 * p384 * p192 = _
    rw [p1536_eq, p768_eq, p384_eq, p192_eq, ← pow_add, ← pow_add, ← pow_add]

/-- Exact identity `pow4096 e = 4096 ^ e` for all `e < 256`. -/
theorem pow4096_eq (e : ℕ) (he : e < 256) : pow4096 e = 4096 ^ e := by
  change 2 ^ (12 * (e % 16)) * p192Pow (e / 16) = 4096 ^ e
  rw [pow_mul, p192Pow_eq (e / 16) (by omega), show (2 : ℕ) ^ 12 = 4096 from rfl, ← pow_add]
  congr 1
  omega

private theorem p256_32_eq : p256_32 = 256 ^ 32 := by
  change 2 ^ 256 = (2 ^ 8) ^ 32; rw [← pow_mul]

private theorem p256_64_eq : p256_64 = 256 ^ 64 := by
  change p256_32 * p256_32 = 256 ^ 64; rw [p256_32_eq, ← pow_add]

private theorem p256_128_eq : p256_128 = 256 ^ 128 := by
  change p256_64 * p256_64 = 256 ^ 128; rw [p256_64_eq, ← pow_add]

private theorem p256Pow_eq (q : ℕ) (hq : q < 8) : p256Pow q = 256 ^ (32 * q) := by
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact p256_32_eq
  · exact p256_64_eq
  · change p256_64 * p256_32 = _; rw [p256_64_eq, p256_32_eq, ← pow_add]
  · exact p256_128_eq
  · change p256_128 * p256_32 = _; rw [p256_128_eq, p256_32_eq, ← pow_add]
  · change p256_128 * p256_64 = _; rw [p256_128_eq, p256_64_eq, ← pow_add]
  · change p256_128 * p256_64 * p256_32 = _
    rw [p256_128_eq, p256_64_eq, p256_32_eq, ← pow_add, ← pow_add]

/-- Exact identity `pow256 k = 256 ^ k` for all `k < 256`. -/
theorem pow256_eq (k : ℕ) (hk : k < 256) : pow256 k = 256 ^ k := by
  change 2 ^ (8 * (k % 32)) * p256Pow (k / 32) = 256 ^ k
  rw [pow_mul, p256Pow_eq (k / 32) (by omega), show (2 : ℕ) ^ 8 = 256 from rfl, ← pow_add]
  congr 1
  omega

/-- Strict upper bound for a base-`B` polynomial with digits `< B`. -/
theorem sum_mul_pow_lt {B m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, a i < B) :
    ∑ i : Fin m, a i * B ^ i.val < B ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin k, a i.castSucc * B ^ i.val < B ^ k :=
      ih (fun i ↦ a i.castSucc) (fun i ↦ ha i.castSucc)
    have h2 : a (Fin.last k) + 1 ≤ B := ha (Fin.last k)
    have h3 : B ^ k + a (Fin.last k) * B ^ k = (a (Fin.last k) + 1) * B ^ k := by ring
    have h4 : (a (Fin.last k) + 1) * B ^ k ≤ B * B ^ k := Nat.mul_le_mul_right _ h2
    have h5 : B * B ^ k = B ^ (k + 1) := by rw [pow_succ, mul_comm]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

/-- Exact base-`B` digit extraction via division and modulo. -/
theorem div_mod_sum_mul_pow {B m : ℕ} (hB : 0 < B) (a : Fin m → ℕ) (ha : ∀ i, a i < B)
    (j : Fin m) :
    (∑ i : Fin m, a i * B ^ i.val) / B ^ j.val % B = a j := by
  induction m with
  | zero => exact j.elim0
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have hfactor : ∑ i : Fin k, a i.succ * B ^ i.succ.val =
        (∑ i : Fin k, a i.succ * B ^ i.val) * B := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ, pow_succ]
      ring
    rw [hfactor]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, pow_zero, mul_one, Nat.div_one, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (ha 0)
    | succ r =>
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ',
        ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (ha 0), zero_add]
      exact ih (fun i ↦ a i.succ) (fun i ↦ ha i.succ) r

/-! ### Pure-GMP 8-Bit Bitwise Operations (`xor8`, `dotMod2`) -/

/-- Pure-GMP 8-bit bitwise XOR using only `Nat.add`, `Nat.mul`, `Nat.div`, `Nat.mod`. -/
@[expose] def xor8 (a b : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add
    (Nat.mod (Nat.add a b) 2)
    (Nat.mul 2 (Nat.mod (Nat.add (Nat.div a 2) (Nat.div b 2)) 2)))
    (Nat.add
    (Nat.mul 4 (Nat.mod (Nat.add (Nat.div a 4) (Nat.div b 4)) 2))
    (Nat.mul 8 (Nat.mod (Nat.add (Nat.div a 8) (Nat.div b 8)) 2))))
    (Nat.add (Nat.add
    (Nat.mul 16 (Nat.mod (Nat.add (Nat.div a 16) (Nat.div b 16)) 2))
    (Nat.mul 32 (Nat.mod (Nat.add (Nat.div a 32) (Nat.div b 32)) 2)))
    (Nat.add
    (Nat.mul 64 (Nat.mod (Nat.add (Nat.div a 64) (Nat.div b 64)) 2))
    (Nat.mul 128 (Nat.mod (Nat.add (Nat.div a 128) (Nat.div b 128)) 2))))

private theorem decide_mod2_eq_xor (x y z : ℕ) (h : z % 2 = (x + y) % 2) :
    decide (z % 2 = 1) = (decide (x % 2 = 1) ^^ decide (y % 2 = 1)) := by
  by_cases hx : x % 2 = 1 <;> by_cases hy : y % 2 = 1 <;> simp [h, hx, hy] <;> omega

/-- `xor8 a b = a ^^^ b` for all bytes `a, b < 256`. -/
theorem xor8_eq (a b : ℕ) (ha : a < 256) (hb : b < 256) : xor8 a b = a ^^^ b := by
  let d : Fin 8 → ℕ := fun i ↦ (a / 2 ^ i.val + b / 2 ^ i.val) % 2
  have hd : ∀ i : Fin 8, d i < 2 := fun i ↦ Nat.mod_lt _ (by norm_num)
  have hsum : xor8 a b = ∑ i : Fin 8, d i * 2 ^ i.val := by
    rw [Fin.sum_univ_eight]
    dsimp only [d]
    change (((a + b) % 2 + 2 * ((a / 2 + b / 2) % 2) +
      (4 * ((a / 4 + b / 4) % 2) + 8 * ((a / 8 + b / 8) % 2))) +
      (16 * ((a / 16 + b / 16) % 2) + 32 * ((a / 32 + b / 32) % 2) +
      (64 * ((a / 64 + b / 64) % 2) + 128 * ((a / 128 + b / 128) % 2)))) = _
    norm_num
    ring
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < 8
  · rw [Nat.testBit_xor, hsum]
    simp only [Nat.testBit_eq_decide_div_mod_eq]
    apply decide_mod2_eq_xor
    exact div_mod_sum_mul_pow (by norm_num) d hd ⟨m, hm⟩
  · have hge : 8 ≤ m := Nat.le_of_not_lt hm
    have hpow : 2 ^ 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hge
    have h1lt : xor8 a b < 2 ^ m := by
      rw [hsum]
      exact lt_of_lt_of_le (sum_mul_pow_lt d hd) hpow
    have h2lt : a ^^^ b < 2 ^ m :=
      lt_of_lt_of_le (Nat.xor_lt_two_pow (by simpa using ha) (by simpa using hb)) hpow
    rw [Nat.testBit_lt_two_pow h1lt, Nat.testBit_lt_two_pow h2lt]

/-- Pure-GMP 8-bit inner product mod 2 (`⟨b, v⟩ mod 2`). -/
@[expose] def dotMod2 (b v : ℕ) : ℕ :=
  Nat.mod (Nat.add (Nat.add (Nat.add
    (Nat.mul (Nat.mod b 2) (Nat.mod v 2))
    (Nat.mul (Nat.mod (Nat.div b 2) 2) (Nat.mod (Nat.div v 2) 2)))
    (Nat.add
    (Nat.mul (Nat.mod (Nat.div b 4) 2) (Nat.mod (Nat.div v 4) 2))
    (Nat.mul (Nat.mod (Nat.div b 8) 2) (Nat.mod (Nat.div v 8) 2))))
    (Nat.add (Nat.add
    (Nat.mul (Nat.mod (Nat.div b 16) 2) (Nat.mod (Nat.div v 16) 2))
    (Nat.mul (Nat.mod (Nat.div b 32) 2) (Nat.mod (Nat.div v 32) 2)))
    (Nat.add
    (Nat.mul (Nat.mod (Nat.div b 64) 2) (Nat.mod (Nat.div v 64) 2))
    (Nat.mul (Nat.mod (Nat.div b 128) 2) (Nat.mod (Nat.div v 128) 2))))) 2

private theorem bit_mul_eq_and_toNat (b y : BitString 8) (k : Fin 8) :
    ((BitString.equivFin 8 b : ℕ) / 2 ^ k.val % 2) *
      ((BitString.equivFin 8 y : ℕ) / 2 ^ k.val % 2) = (b k && y k).toNat := by
  have hb := testBit_val_equivFin b k
  have hy := testBit_val_equivFin y k
  simp only [Nat.testBit_eq_decide_div_mod_eq] at hb hy
  rw [← hb, ← hy]
  by_cases h1 : (BitString.equivFin 8 b : ℕ) / 2 ^ k.val % 2 = 1 <;>
    by_cases h2 : (BitString.equivFin 8 y : ℕ) / 2 ^ k.val % 2 = 1 <;>
    simp [h1, h2] <;> omega

private theorem bool_xor_sum_mod2 (a b : Bool) :
    (a.toNat + b.toNat) % 2 = (a ^^ b).toNat := by
  cases a <;> cases b <;> rfl

/-- `dotMod2 (equivFin 8 b) (equivFin 8 y) = (parityOn (maskOfBitString b) y).toNat`. -/
theorem dotMod2_eq_parityOn_toNat (b y : BitString 8) :
    dotMod2 (BitString.equivFin 8 b : ℕ) (BitString.equivFin 8 y : ℕ) =
      (parityOn (maskOfBitString b) y).toNat := by
  rw [parityOn_eq_sum]
  have hsum : ∑ i ∈ maskOfBitString b, y i = ∑ i : Fin 8, (b i && y i) := by
    rw [← Finset.univ_inter (maskOfBitString b), ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mem_maskOfBitString]
    cases b i <;> simp [Bool.zero_eq_false]
  rw [hsum, Fin.sum_univ_eight]
  have h0 := bit_mul_eq_and_toNat b y 0
  have h1 := bit_mul_eq_and_toNat b y 1
  have h2 := bit_mul_eq_and_toNat b y 2
  have h3 := bit_mul_eq_and_toNat b y 3
  have h4 := bit_mul_eq_and_toNat b y 4
  have h5 := bit_mul_eq_and_toNat b y 5
  have h6 := bit_mul_eq_and_toNat b y 6
  have h7 := bit_mul_eq_and_toNat b y 7
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  change ((((BitString.equivFin 8 b : ℕ) % 2 * ((BitString.equivFin 8 y : ℕ) % 2) +
    (BitString.equivFin 8 b : ℕ) / 2 % 2 * ((BitString.equivFin 8 y : ℕ) / 2 % 2)) +
    ((BitString.equivFin 8 b : ℕ) / 4 % 2 * ((BitString.equivFin 8 y : ℕ) / 4 % 2) +
    (BitString.equivFin 8 b : ℕ) / 8 % 2 * ((BitString.equivFin 8 y : ℕ) / 8 % 2))) +
    (((BitString.equivFin 8 b : ℕ) / 16 % 2 * ((BitString.equivFin 8 y : ℕ) / 16 % 2) +
    (BitString.equivFin 8 b : ℕ) / 32 % 2 * ((BitString.equivFin 8 y : ℕ) / 32 % 2)) +
    ((BitString.equivFin 8 b : ℕ) / 64 % 2 * ((BitString.equivFin 8 y : ℕ) / 64 % 2) +
    (BitString.equivFin 8 b : ℕ) / 128 % 2 * ((BitString.equivFin 8 y : ℕ) / 128 % 2)))) % 2 = _
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [Bool.add_eq_xor]
  have hmod8 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Bool,
      (((x0.toNat + x1.toNat) + (x2.toNat + x3.toNat)) +
       ((x4.toNat + x5.toNat) + (x6.toNat + x7.toNat))) % 2 =
      (((((((x0 ^^ x1) ^^ x2) ^^ x3) ^^ x4) ^^ x5) ^^ x6) ^^ x7).toNat := by
    intro x0 x1 x2 x3 x4 x5 x6 x7
    have h2' (a b : ℕ) : (a + b) % 2 = (a % 2 + b % 2) % 2 := Nat.add_mod a b 2
    rw [h2', h2' (x0.toNat + x1.toNat), h2' (x4.toNat + x5.toNat),
      bool_xor_sum_mod2, bool_xor_sum_mod2, bool_xor_sum_mod2, bool_xor_sum_mod2,
      bool_xor_sum_mod2, bool_xor_sum_mod2, bool_xor_sum_mod2]
    congr 1
    simp
  exact hmod8 _ _ _ _ _ _ _ _

/-! ### Base-`256` and Base-`4096` Grid Packing -/

/-- Pack a row of bytes in base `256` (LSB-first). -/
@[expose] def packList8 : List ℕ → ℕ
  | [] => 0
  | v :: vs => Nat.add v (Nat.mul (packList8 vs) 256)

/-- Pack a 16×16 grid of bytes into a single 2048-bit `ℕ` (row-major, base `256`). -/
@[expose] def packGrid8 : List (List ℕ) → ℕ
  | [] => 0
  | r :: rs => Nat.add (packList8 r) (Nat.mul (packGrid8 rs) (Nat.pow 2 128))

/-- `O(1)` GMP byte lookup in a packed base-`256` table. -/
@[expose] def getByte (tbl k : ℕ) : ℕ :=
  Nat.mod (Nat.div tbl (pow256 k)) 256

/-- Pack a row of mapped values in base `4096` (12-bit lanes, LSB-first). -/
@[expose] def packList12 (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: vs => Nat.add (f v) (Nat.mul (packList12 f vs) 4096)

/-- Pack a 16×16 grid of mapped values into 256 12-bit lanes in a single `ℕ`. -/
@[expose] def packGrid12 (f : ℕ → ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | r :: rs => Nat.add (packList12 f r) (Nat.mul (packGrid12 f rs) p192)

private theorem packList8_eq_sum (l : List ℕ) :
    packList8 l = ∑ i : Fin l.length, l.getD i.val 0 * 256 ^ i.val := by
  induction l with
  | nil => simp [packList8]
  | cons a t ih =>
    change a + packList8 t * 256 = _
    simp only [List.length_cons]
    rw [ih, Fin.sum_univ_succ, Finset.sum_mul]
    simp only [Fin.val_zero, pow_zero, mul_one, List.getD_cons_zero, Fin.val_succ,
      List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ]
    ring

private theorem packList12_eq_sum (f : ℕ → ℕ) (l : List ℕ) :
    packList12 f l = ∑ i : Fin l.length, f (l.getD i.val 0) * 4096 ^ i.val := by
  induction l with
  | nil => simp [packList12]
  | cons a t ih =>
    change f a + packList12 f t * 4096 = _
    simp only [List.length_cons]
    rw [ih, Fin.sum_univ_succ, Finset.sum_mul]
    simp only [Fin.val_zero, pow_zero, mul_one, List.getD_cons_zero, Fin.val_succ,
      List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ]
    ring

private theorem packGrid8_eq_sum_aux (rows : List (List ℕ)) (hcols : ∀ r ∈ rows, r.length = 16) :
    packGrid8 rows =
      ∑ r : Fin rows.length,
        (∑ c : Fin 16, (rows.getD r.val []).getD c.val 0 * 256 ^ c.val) * 256 ^ (16 * r.val) := by
  induction rows with
  | nil => simp [packGrid8]
  | cons r rs ih =>
    have hr : r.length = 16 := hcols r (List.mem_cons_self ..)
    have hrs : ∀ r' ∈ rs, r'.length = 16 := fun r' hr' ↦ hcols r' (List.mem_cons_of_mem _ hr')
    have h128 : (2 : ℕ) ^ 128 = 256 ^ 16 := by
      rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]
    change packList8 r + packGrid8 rs * 2 ^ 128 = _
    simp only [List.length_cons]
    rw [packList8_eq_sum, ih hrs, h128, Fin.sum_univ_succ, Finset.sum_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [Fin.val_zero, mul_zero, pow_zero, mul_one, List.getD_cons_zero]
      exact Fintype.sum_equiv (finCongr hr) _ _ (fun i ↦ rfl)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ, List.getD_cons_succ]
      rw [mul_assoc, ← pow_add, show 16 * i.val + 16 = 16 * (i.val + 1) by omega]

/-- Exact base-`256` polynomial representation of `packGrid8 rows`. -/
theorem packGrid8_eq_sum (rows : List (List ℕ)) (hrows : rows.length = 16)
    (hcols : ∀ r ∈ rows, r.length = 16) :
    packGrid8 rows =
      ∑ i : Fin 256, ((rows.getD (i.val / 16) []).getD (i.val % 16) 0) * 256 ^ i.val := by
  rw [packGrid8_eq_sum_aux rows hcols]
  let e : Fin rows.length × Fin 16 ≃ Fin 256 :=
    { toFun := fun p ↦ ⟨16 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      invFun := fun i ↦ (⟨i.val / 16, by omega⟩, ⟨i.val % 16, Nat.mod_lt _ (by norm_num)⟩)
      left_inv := fun p ↦ by
        ext
        · dsimp only; have := p.2.isLt; omega
        · dsimp only; have := p.2.isLt; omega
      right_inv := fun i ↦ by
        apply Fin.ext
        dsimp only
        omega }
  rw [← Fintype.sum_equiv e (fun p ↦ ((rows.getD p.1.val []).getD p.2.val 0) *
      256 ^ (16 * p.1.val + p.2.val)) _ (fun p ↦ by
    dsimp only [e, Equiv.coe_fn_mk]
    have hp2 := p.2.isLt
    have hdiv : (16 * p.1.val + p.2.val) / 16 = p.1.val := by omega
    have hmod : (16 * p.1.val + p.2.val) % 16 = p.2.val := by omega
    rw [hdiv, hmod])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [mul_assoc, ← pow_add, add_comm c.val]

/-- Exact byte lookup in `packGrid8 rows` when all entries are `< 256`. -/
theorem getByte_packGrid8 (rows : List (List ℕ)) (hrows : rows.length = 16)
    (hcols : ∀ r ∈ rows, r.length = 16)
    (hlt : ∀ i < 256, (rows.getD (i / 16) []).getD (i % 16) 0 < 256)
    (k : ℕ) (hk : k < 256) :
    getByte (packGrid8 rows) k = (rows.getD (k / 16) []).getD (k % 16) 0 := by
  change (packGrid8 rows) / pow256 k % 256 = _
  rw [packGrid8_eq_sum rows hrows hcols, pow256_eq k hk]
  exact div_mod_sum_mul_pow (by norm_num)
    (fun i : Fin 256 ↦ (rows.getD (i.val / 16) []).getD (i.val % 16) 0)
    (fun i ↦ hlt i.val i.isLt) ⟨k, hk⟩

private theorem packGrid12_eq_sum_aux (f : ℕ → ℕ) (rows : List (List ℕ))
    (hcols : ∀ r ∈ rows, r.length = 16) :
    packGrid12 f rows =
      ∑ r : Fin rows.length,
        (∑ c : Fin 16, f ((rows.getD r.val []).getD c.val 0) * 4096 ^ c.val) *
          4096 ^ (16 * r.val) := by
  induction rows with
  | nil => simp [packGrid12]
  | cons r rs ih =>
    have hr : r.length = 16 := hcols r (List.mem_cons_self ..)
    have hrs : ∀ r' ∈ rs, r'.length = 16 := fun r' hr' ↦ hcols r' (List.mem_cons_of_mem _ hr')
    change packList12 f r + packGrid12 f rs * p192 = _
    simp only [List.length_cons]
    rw [packList12_eq_sum, ih hrs, p192_eq, Fin.sum_univ_succ, Finset.sum_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [Fin.val_zero, mul_zero, pow_zero, mul_one, List.getD_cons_zero]
      exact Fintype.sum_equiv (finCongr hr) _ _ (fun i ↦ rfl)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ, List.getD_cons_succ]
      rw [mul_assoc, ← pow_add, show 16 * i.val + 16 = 16 * (i.val + 1) by omega]

/-- Exact base-`4096` polynomial representation of `packGrid12 f rows`. -/
theorem packGrid12_eq_sum (f : ℕ → ℕ) (rows : List (List ℕ)) (hrows : rows.length = 16)
    (hcols : ∀ r ∈ rows, r.length = 16) :
    packGrid12 f rows =
      ∑ i : Fin 256, f ((rows.getD (i.val / 16) []).getD (i.val % 16) 0) * 4096 ^ i.val := by
  rw [packGrid12_eq_sum_aux f rows hcols]
  let e : Fin rows.length × Fin 16 ≃ Fin 256 :=
    { toFun := fun p ↦ ⟨16 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      invFun := fun i ↦ (⟨i.val / 16, by omega⟩, ⟨i.val % 16, Nat.mod_lt _ (by norm_num)⟩)
      left_inv := fun p ↦ by
        ext
        · dsimp only; have := p.2.isLt; omega
        · dsimp only; have := p.2.isLt; omega
      right_inv := fun i ↦ by
        apply Fin.ext
        dsimp only
        omega }
  rw [← Fintype.sum_equiv e (fun p ↦ f ((rows.getD p.1.val []).getD p.2.val 0) *
      4096 ^ (16 * p.1.val + p.2.val)) _ (fun p ↦ by
    dsimp only [e, Equiv.coe_fn_mk]
    have hp2 := p.2.isLt
    have hdiv : (16 * p.1.val + p.2.val) / 16 = p.1.val := by omega
    have hmod : (16 * p.1.val + p.2.val) % 16 = p.2.val := by omega
    rw [hdiv, hmod])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [mul_assoc, ← pow_add, add_comm c.val]

/-! ### Pure-GMP SWAR Fast Walsh-Hadamard Transform (`swarFWHTMax`) -/

/-- Decimation-in-frequency SWAR FWHT over 12-bit lanes (`k ≤ 8`), returning
`max_{A} |W(A)|` (when `skipZero = false`) or `max_{A ≠ ∅} |W(A)|` (when `skipZero = true`). -/
@[expose] def swarFWHTMax : ℕ → ℕ → Bool → ℕ → ℕ
  | 0, c, skipZero, p =>
    if skipZero then 0 else if Nat.ble c p then Nat.sub p c else Nat.sub c p
  | k + 1, c, skipZero, p =>
    let B := powB12 k
    let lo := Nat.mod p B
    let hi := Nat.div p B
    let c2 := Nat.mul 2 c
    let off := Nat.mul c2 (ones12 k)
    natMax (swarFWHTMax k c2 skipZero (Nat.add lo hi))
           (swarFWHTMax k c2 false (Nat.sub (Nat.add off lo) hi))

private def walshGen {k : ℕ} (f : BitString k → ℤ) (A : Finset (Fin k)) : ℤ :=
  ∑ x : BitString k, if parityOn A x then -f x else f x

private theorem val_equivFin_snoc {n : ℕ} (y : BitString n) (b : Bool) :
    (BitString.equivFin (n + 1) (Fin.snoc y b) : ℕ) =
      (BitString.equivFin n y : ℕ) + b.toNat * 2 ^ n := by
  rw [val_equivFin_succ, Fin.init_snoc, Fin.snoc_last]

private theorem parityOn_map_castSucc {k : ℕ} (A' : Finset (Fin k)) (y : BitString k) (b : Bool) :
    parityOn (A'.map Fin.castSuccEmb) (Fin.snoc y b) = parityOn A' y := by
  simp only [parityOn_eq_sum, Finset.sum_map, Fin.castSuccEmb_apply, Fin.snoc_castSucc]

private theorem parityOn_insert_last {k : ℕ} (A' : Finset (Fin k)) (y : BitString k) (b : Bool) :
    parityOn (insert (Fin.last k) (A'.map Fin.castSuccEmb)) (Fin.snoc y b) =
      (b ^^ parityOn A' y) := by
  have hnot : Fin.last k ∉ A'.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro i _ h
    exact Fin.castSucc_ne_last i h
  rw [parityOn_eq_sum, Finset.sum_insert hnot, Fin.snoc_last, Bool.add_eq_xor]
  congr 1
  simp only [parityOn_eq_sum, Finset.sum_map, Fin.castSuccEmb_apply, Fin.snoc_castSucc]

private theorem walshGen_map_castSucc {k : ℕ} (f : BitString (k + 1) → ℤ) (A' : Finset (Fin k)) :
    walshGen f (A'.map Fin.castSuccEmb) =
      walshGen (fun y ↦ f (Fin.snoc y false) + f (Fin.snoc y true)) A' := by
  unfold walshGen
  let e : BitString (k + 1) ≃ BitString k × Bool :=
    { toFun := fun x ↦ (Fin.init x, x (Fin.last k))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun x ↦ Fin.snoc_init_self x
      right_inv := fun p ↦ by ext <;> simp }
  rw [Fintype.sum_equiv e _ (fun p ↦
      if parityOn (A'.map Fin.castSuccEmb) (Fin.snoc p.1 p.2) then -f (Fin.snoc p.1 p.2)
      else f (Fin.snoc p.1 p.2)) (fun x ↦ by simp [e])]
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [parityOn_map_castSucc]
  split_ifs <;> ring

private theorem walshGen_insert_last {k : ℕ} (f : BitString (k + 1) → ℤ) (A' : Finset (Fin k)) :
    walshGen f (insert (Fin.last k) (A'.map Fin.castSuccEmb)) =
      walshGen (fun y ↦ f (Fin.snoc y false) - f (Fin.snoc y true)) A' := by
  unfold walshGen
  let e : BitString (k + 1) ≃ BitString k × Bool :=
    { toFun := fun x ↦ (Fin.init x, x (Fin.last k))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun x ↦ Fin.snoc_init_self x
      right_inv := fun p ↦ by ext <;> simp }
  rw [Fintype.sum_equiv e _ (fun p ↦
      if parityOn (insert (Fin.last k) (A'.map Fin.castSuccEmb)) (Fin.snoc p.1 p.2) then
        -f (Fin.snoc p.1 p.2)
      else f (Fin.snoc p.1 p.2)) (fun x ↦ by simp [e])]
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [parityOn_insert_last, Bool.false_xor, Bool.true_xor]
  cases parityOn A' y <;> simp <;> ring

private theorem finset_fin_succ_decomp {k : ℕ} (A : Finset (Fin (k + 1))) :
    (∃ A' : Finset (Fin k), A = A'.map Fin.castSuccEmb) ∨
      (∃ A' : Finset (Fin k), A = insert (Fin.last k) (A'.map Fin.castSuccEmb)) := by
  let A' : Finset (Fin k) := Finset.univ.filter fun i ↦ i.castSucc ∈ A
  by_cases hlast : Fin.last k ∈ A
  · right
    refine ⟨A', ?_⟩
    ext j
    cases j using Fin.lastCases with
    | last => simp [hlast]
    | cast i =>
      simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
        Fin.castSucc_inj, exists_eq_right, A', Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hj ↦ Or.inr hj, fun h ↦ h.elim (fun heq ↦ (Fin.castSucc_ne_last i heq).elim) id⟩
  · left
    refine ⟨A', ?_⟩
    ext j
    cases j using Fin.lastCases with
    | last =>
      simp only [Finset.mem_map, Fin.castSuccEmb_apply]
      exact ⟨fun h ↦ (hlast h).elim, fun ⟨i, _, hi⟩ ↦ (Fin.castSucc_ne_last i hi).elim⟩
    | cast i =>
      simp [A']

private theorem swarFWHTMax_spec (k c : ℕ) (skipZero : Bool) (f : BitString k → ℤ)
    (hk : k ≤ 8) (hc : 0 < c) (hbound : 2 * c * 2 ^ k ≤ 512)
    (hf : ∀ x, -(c : ℤ) ≤ f x ∧ f x ≤ (c : ℤ)) :
    swarFWHTMax k c skipZero
      (∑ x : BitString k, (f x + (c : ℤ)).toNat * 4096 ^ (BitString.equivFin k x : ℕ)) =
    if skipZero then
      (Finset.univ.erase (∅ : Finset (Fin k))).sup fun A ↦ (walshGen f A).natAbs
    else
      Finset.univ.sup fun A ↦ (walshGen f A).natAbs := by
  induction k generalizing c skipZero with
  | zero =>
    have huniv_x : (Finset.univ : Finset (BitString 0)) = {0} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim _ _
    have huniv_A : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext A; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext i; exact i.elim0
    have hidx0 : (BitString.equivFin 0 0 : ℕ) = 0 := val_equivFin_false 0
    rw [huniv_x, Finset.sum_singleton, hidx0, pow_zero, mul_one]
    cases skipZero
    · simp only [swarFWHTMax, Bool.false_eq_true, ↓reduceIte, huniv_A, Finset.sup_singleton,
        walshGen, huniv_x, Finset.sum_singleton, parityOn_empty]
      have hnonneg : 0 ≤ f 0 + (c : ℤ) := by have := (hf 0).1; omega
      split_ifs with hle
      · rw [Nat.ble_eq] at hle
        change (f 0 + (c : ℤ)).toNat - c = (f 0).natAbs
        omega
      · rw [Nat.ble_eq] at hle
        change c - (f 0 + (c : ℤ)).toNat = (f 0).natAbs
        omega
    · simp only [swarFWHTMax, ↓reduceIte, huniv_A, Finset.erase_singleton, Finset.sup_empty]
      rfl
  | succ m ih =>
    have hm8 : m < 8 := by omega
    let f0 : BitString m → ℤ := fun y ↦ f (Fin.snoc y false)
    let f1 : BitString m → ℤ := fun y ↦ f (Fin.snoc y true)
    let L : ℕ := ∑ y : BitString m, (f0 y + (c : ℤ)).toNat * 4096 ^ (BitString.equivFin m y : ℕ)
    let R : ℕ := ∑ y : BitString m, (f1 y + (c : ℤ)).toNat * 4096 ^ (BitString.equivFin m y : ℕ)
    have hsplit : (∑ x : BitString (m + 1),
        (f x + (c : ℤ)).toNat * 4096 ^ (BitString.equivFin (m + 1) x : ℕ)) =
        L + R * 4096 ^ (2 ^ m) := by
      let e : BitString (m + 1) ≃ BitString m × Bool :=
        { toFun := fun x ↦ (Fin.init x, x (Fin.last m))
          invFun := fun p ↦ Fin.snoc p.1 p.2
          left_inv := fun x ↦ Fin.snoc_init_self x
          right_inv := fun p ↦ by ext <;> simp }
      rw [Fintype.sum_equiv e _ (fun p ↦ (f (Fin.snoc p.1 p.2) + (c : ℤ)).toNat *
          4096 ^ (BitString.equivFin (m + 1) (Fin.snoc p.1 p.2) : ℕ)) (fun x ↦ by simp [e])]
      rw [Fintype.sum_prod_type_right, Fintype.sum_bool, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [val_equivFin_snoc]; simp [f0]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [val_equivFin_snoc]
        simp only [f1, Bool.toNat_true, one_mul, pow_add, mul_assoc]
    have hL_lt : L < 4096 ^ (2 ^ m) := by
      have hL_fin : L = ∑ i : Fin (2 ^ m),
          (f0 ((BitString.equivFin m).symm i) + (c : ℤ)).toNat * 4096 ^ i.val := by
        exact Fintype.sum_equiv (BitString.equivFin m) _ _ (fun y ↦ by simp)
      rw [hL_fin]
      refine sum_mul_pow_lt _ fun i ↦ ?_
      have hle := (hf (Fin.snoc ((BitString.equivFin m).symm i) false)).2
      have h2c : 2 * c ≤ 512 := by
        have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
        nlinarith
      dsimp only [f0]
      omega
    have hmod : (L + R * 4096 ^ (2 ^ m)) % 4096 ^ (2 ^ m) = L := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hL_lt]
    have hdiv : (L + R * 4096 ^ (2 ^ m)) / 4096 ^ (2 ^ m) = R := by
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hL_lt, zero_add]
    have hL_add_R : L + R = ∑ y : BitString m,
        ((f0 y + f1 y) + ((2 * c : ℕ) : ℤ)).toNat * 4096 ^ (BitString.equivFin m y : ℕ) := by
      dsimp only [L, R]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← add_mul]
      congr 1
      have h0 := hf (Fin.snoc y false)
      have h1 := hf (Fin.snoc y true)
      dsimp only [f0, f1]
      omega
    have hones : ones12 m = ∑ y : BitString m, 4096 ^ (BitString.equivFin m y : ℕ) := by
      rw [ones12_eq m hm8, ← Fin.sum_univ_eq_sum_range]
      exact (Fintype.sum_equiv (BitString.equivFin m) _ _ (fun y ↦ rfl)).symm
    have hdiff : (2 * c) * ones12 m + L - R = ∑ y : BitString m,
        ((f0 y - f1 y) + ((2 * c : ℕ) : ℤ)).toNat * 4096 ^ (BitString.equivFin m y : ℕ) := by
      symm
      apply Nat.eq_sub_of_add_eq
      dsimp only [L, R]
      rw [hones, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← add_mul, ← add_mul]
      congr 1
      have h0 := hf (Fin.snoc y false)
      have h1 := hf (Fin.snoc y true)
      dsimp only [f0, f1]
      omega
    have hstep : swarFWHTMax (m + 1) c skipZero (L + R * 4096 ^ (2 ^ m)) =
        max (swarFWHTMax m (2 * c) skipZero (L + R))
            (swarFWHTMax m (2 * c) false ((2 * c) * ones12 m + L - R)) := by
      dsimp only [swarFWHTMax]
      change natMax
        (swarFWHTMax m (2 * c) skipZero
          ((L + R * 4096 ^ (2 ^ m)) % powB12 m + (L + R * 4096 ^ (2 ^ m)) / powB12 m))
        (swarFWHTMax m (2 * c) false
          ((2 * c) * ones12 m + (L + R * 4096 ^ (2 ^ m)) % powB12 m -
            (L + R * 4096 ^ (2 ^ m)) / powB12 m)) = _
      rw [powB12_eq m hm8, hmod, hdiv, natMax_eq]
    rw [hsplit, hstep, hL_add_R, hdiff]
    have hbound' : 2 * (2 * c) * 2 ^ m ≤ 512 := by
      have hp : 2 * (2 * c) * 2 ^ m = 2 * c * 2 ^ (m + 1) := by rw [pow_succ]; ring
      omega
    have hfadd : ∀ y, -((2 * c : ℕ) : ℤ) ≤ f0 y + f1 y ∧ f0 y + f1 y ≤ ((2 * c : ℕ) : ℤ) := by
      intro y
      have h0 := hf (Fin.snoc y false)
      have h1 := hf (Fin.snoc y true)
      dsimp only [f0, f1]
      omega
    have hfsub : ∀ y, -((2 * c : ℕ) : ℤ) ≤ f0 y - f1 y ∧ f0 y - f1 y ≤ ((2 * c : ℕ) : ℤ) := by
      intro y
      have h0 := hf (Fin.snoc y false)
      have h1 := hf (Fin.snoc y true)
      dsimp only [f0, f1]
      omega
    rw [ih (2 * c) skipZero (fun y ↦ f0 y + f1 y) (by omega) (by omega) hbound' hfadd,
      ih (2 * c) false (fun y ↦ f0 y - f1 y) (by omega) (by omega) hbound' hfsub]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases skipZero
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine le_antisymm ?_ ?_
      · refine max_le ?_ ?_
        · refine Finset.sup_le fun A' _ ↦ ?_
          rw [← walshGen_map_castSucc f A']
          exact Finset.le_sup (f := fun A ↦ (walshGen f A).natAbs) (Finset.mem_univ _)
        · refine Finset.sup_le fun A' _ ↦ ?_
          rw [← walshGen_insert_last f A']
          exact Finset.le_sup (f := fun A ↦ (walshGen f A).natAbs) (Finset.mem_univ _)
      · refine Finset.sup_le fun A _ ↦ ?_
        rcases finset_fin_succ_decomp A with ⟨A', rfl⟩ | ⟨A', rfl⟩
        · rw [walshGen_map_castSucc]
          exact le_trans (Finset.le_sup (f := fun B ↦ (walshGen (fun y ↦ f0 y + f1 y) B).natAbs)
            (Finset.mem_univ A')) (le_max_left _ _)
        · rw [walshGen_insert_last]
          exact le_trans (Finset.le_sup (f := fun B ↦ (walshGen (fun y ↦ f0 y - f1 y) B).natAbs)
            (Finset.mem_univ A')) (le_max_right _ _)
    · simp only [↓reduceIte]
      refine le_antisymm ?_ ?_
      · refine max_le ?_ ?_
        · refine Finset.sup_le fun A' hA' ↦ ?_
          have hne : A'.map Fin.castSuccEmb ≠ ∅ := by
            intro hempty
            exact (Finset.mem_erase.mp hA').1 (Finset.map_eq_empty.mp hempty)
          rw [← walshGen_map_castSucc f A']
          exact Finset.le_sup (f := fun A ↦ (walshGen f A).natAbs)
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
        · refine Finset.sup_le fun A' _ ↦ ?_
          have hne : insert (Fin.last m) (A'.map Fin.castSuccEmb) ≠ ∅ :=
            Finset.insert_ne_empty _ _
          rw [← walshGen_insert_last f A']
          exact Finset.le_sup (f := fun A ↦ (walshGen f A).natAbs)
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      · refine Finset.sup_le fun A hA ↦ ?_
        rcases finset_fin_succ_decomp A with ⟨A', rfl⟩ | ⟨A', rfl⟩
        · have hne : A' ≠ ∅ := fun h0 ↦ by
            rw [h0, Finset.map_empty] at hA
            exact (Finset.mem_erase.mp hA).1 rfl
          rw [walshGen_map_castSucc]
          exact le_trans (Finset.le_sup (f := fun B ↦ (walshGen (fun y ↦ f0 y + f1 y) B).natAbs)
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ A'⟩)) (le_max_left _ _)
        · rw [walshGen_insert_last]
          exact le_trans (Finset.le_sup (f := fun B ↦ (walshGen (fun y ↦ f0 y - f1 y) B).natAbs)
            (Finset.mem_univ A')) (le_max_right _ _)

private theorem walshGen_bool_eq_walshCoeff {n : ℕ} (g : BooleanFunction n) (A : Finset (Fin n)) :
    walshGen (fun x ↦ if g x then (-1 : ℤ) else 1) A = walshCoeff g A := by
  rw [walshGen, walshCoeff_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  cases g x <;> cases parityOn A x <;> rfl

/-- Exact SWAR FWHT soundness for `walshMax g` on `8`-bit Boolean functions (`skipZero = false`). -/
theorem swarFWHTMax_eq_walshMax (g : BooleanFunction 8) (p : ℕ)
    (hp : p = ∑ i : Fin 256,
      (if g ((BitString.equivFin 8).symm i) then 0 else 2) * 4096 ^ i.val) :
    swarFWHTMax 8 1 false p = walshMax g := by
  have hsum : p = ∑ x : BitString 8,
      ((if g x then (-1 : ℤ) else 1) + ((1 : ℕ) : ℤ)).toNat *
        4096 ^ (BitString.equivFin 8 x : ℕ) := by
    rw [hp]
    refine (Fintype.sum_equiv (BitString.equivFin 8) _ _ fun x ↦ ?_).symm
    simp only [Equiv.symm_apply_apply]
    cases g x <;> rfl
  rw [hsum, swarFWHTMax_spec 8 1 false (fun x ↦ if g x then (-1 : ℤ) else 1)
    le_rfl (by norm_num) (by norm_num) (fun x ↦ by cases g x <;> norm_num)]
  simp only [Bool.false_eq_true, ↓reduceIte, walshMax_eq_sup]
  refine Finset.sup_congr rfl fun A _ ↦ ?_
  rw [walshGen_bool_eq_walshCoeff]

/-- Exact SWAR FWHT soundness for `max_{A ≠ ∅} |walshCoeff g A|` on `8`-bit Boolean functions
(`skipZero = true`). -/
theorem swarFWHTMax_eq_sup_nonzero (g : BooleanFunction 8) (p : ℕ)
    (hp : p = ∑ i : Fin 256,
      (if g ((BitString.equivFin 8).symm i) then 0 else 2) * 4096 ^ i.val) :
    swarFWHTMax 8 1 true p =
      (Finset.univ.erase (∅ : Finset (Fin 8))).sup fun A ↦ (walshCoeff g A).natAbs := by
  have hsum : p = ∑ x : BitString 8,
      ((if g x then (-1 : ℤ) else 1) + ((1 : ℕ) : ℤ)).toNat *
        4096 ^ (BitString.equivFin 8 x : ℕ) := by
    rw [hp]
    refine (Fintype.sum_equiv (BitString.equivFin 8) _ _ fun x ↦ ?_).symm
    simp only [Equiv.symm_apply_apply]
    cases g x <;> rfl
  rw [hsum, swarFWHTMax_spec 8 1 true (fun x ↦ if g x then (-1 : ℤ) else 1)
    le_rfl (by norm_num) (by norm_num) (fun x ↦ by cases g x <;> norm_num)]
  simp only [↓reduceIte]
  refine Finset.sup_congr rfl fun A _ ↦ ?_
  rw [walshGen_bool_eq_walshCoeff]

/-! ### Pure-GMP Half-Pair SWAR DDT Engine (`maxLane12`, `ddtRowMaxNat`) -/

/-- Extract the maximum 12-bit lane across `2 ^ k` lanes packed into `h` (recursion depth `k`). -/
@[expose] def maxLane12 : ℕ → ℕ → ℕ
  | 0, h => h
  | k + 1, h =>
    let B := powB12 k
    natMax (maxLane12 k (Nat.mod h B)) (maxLane12 k (Nat.div h B))

/-- Soundness of `maxLane12`: for `k ≤ 8` and lane counts `< 4096`, `maxLane12 k` equals the
supremum over `Fin (2 ^ k)`. -/
theorem maxLane12_eq_sup (k : ℕ) (hk : k ≤ 8) (cnt : Fin (2 ^ k) → ℕ)
    (hcnt : ∀ i, cnt i < 4096) :
    maxLane12 k (∑ i : Fin (2 ^ k), cnt i * 4096 ^ i.val) = Finset.univ.sup cnt := by
  induction k with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {0} := by
      ext y; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      have hy : y.val < 1 := by simp
      exact Fin.ext (by omega)
    rw [huniv, Finset.sum_singleton, Finset.sup_singleton]
    simp [maxLane12]
  | succ m ih =>
    have hm8 : m < 8 := by omega
    let cntL : Fin (2 ^ m) → ℕ := fun j ↦ cnt ⟨j.val, by have := j.isLt; rw [pow_succ]; omega⟩
    let cntR : Fin (2 ^ m) → ℕ :=
      fun j ↦ cnt ⟨2 ^ m + j.val, by have := j.isLt; rw [pow_succ]; omega⟩
    let L : ℕ := ∑ j : Fin (2 ^ m), cntL j * 4096 ^ j.val
    let R : ℕ := ∑ j : Fin (2 ^ m), cntR j * 4096 ^ j.val
    have hsplit : (∑ i : Fin (2 ^ (m + 1)), cnt i * 4096 ^ i.val) = L + R * 4096 ^ (2 ^ m) := by
      rw [← Fintype.sum_equiv (finSumPow2Equiv m) _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [finSumPow2Equiv, Equiv.coe_fn_mk, Sum.elim_inr, cntR]
      rw [pow_add 4096 (2 ^ m) j.val, mul_assoc, mul_comm (4096 ^ (2 ^ m))]
    have hL_lt : L < 4096 ^ (2 ^ m) := sum_mul_pow_lt cntL (fun j ↦ hcnt _)
    have hmod : (L + R * 4096 ^ (2 ^ m)) % 4096 ^ (2 ^ m) = L := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hL_lt]
    have hdiv : (L + R * 4096 ^ (2 ^ m)) / 4096 ^ (2 ^ m) = R := by
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hL_lt, zero_add]
    rw [hsplit]
    change natMax (maxLane12 m ((L + R * 4096 ^ (2 ^ m)) % powB12 m))
      (maxLane12 m ((L + R * 4096 ^ (2 ^ m)) / powB12 m)) = _
    rw [powB12_eq m hm8, hmod, hdiv, natMax_eq, ih (by omega) cntL (fun j ↦ hcnt _),
      ih (by omega) cntR (fun j ↦ hcnt _)]
    refine le_antisymm ?_ ?_
    · refine max_le ?_ ?_
      · refine Finset.sup_le fun j _ ↦ Finset.le_sup (f := cnt) (Finset.mem_univ _)
      · refine Finset.sup_le fun j _ ↦ Finset.le_sup (f := cnt) (Finset.mem_univ _)
    · refine Finset.sup_le fun i _ ↦ ?_
      by_cases hi : i.val < 2 ^ m
      · exact le_trans (Finset.le_sup (f := cntL) (Finset.mem_univ ⟨i.val, hi⟩)) (le_max_left _ _)
      · have hi' : i.val - 2 ^ m < 2 ^ m := by
          have hil := i.isLt
          have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
          omega
        have hEq : cnt i = cntR ⟨i.val - 2 ^ m, hi'⟩ := by
          dsimp only [cntR]; congr 1; apply Fin.ext; dsimp only; omega
        rw [hEq]
        exact le_trans
          (Finset.le_sup (f := cntR) (Finset.mem_univ (⟨i.val - 2 ^ m, hi'⟩ : Fin (2 ^ m))))
          (le_max_right _ _)

/-- Half-pair pure-GMP SWAR DDT row maximum for nonzero input difference `dx` on a packed
base-`256` S-box table `tbl`. -/
@[expose] def ddtRowMaxNat (tbl dx : ℕ) : ℕ :=
  let h := sumPow2 8 0 fun k ↦
    let k' := xor8 k dx
    if Nat.ble k' k then 0 else pow4096 (xor8 (getByte tbl k) (getByte tbl k'))
  Nat.mul 2 (maxLane12 8 h)

/-- Exact soundness of `ddtRowMaxNat`: for any 8-bit S-box `S` encoded in `tbl` and any nonzero
input difference `dx ≠ 0`, `ddtRowMax S dx = ddtRowMaxNat tbl (equivFin 8 dx)`. -/
theorem ddtRowMax_eq_ddtRowMaxNat (S : BitString 8 → BitString 8) (tbl : ℕ)
    (htbl : ∀ x : BitString 8,
      getByte tbl (BitString.equivFin 8 x : ℕ) = (BitString.equivFin 8 (S x) : ℕ))
    (dx : BitString 8) (hdx : dx ≠ 0) :
    ddtRowMax S dx = ddtRowMaxNat tbl (BitString.equivFin 8 dx : ℕ) := by
  let halfCnt : Fin (2 ^ 8) → ℕ := fun dy ↦
    #{x : BitString 8 |
      (BitString.equivFin 8 x : ℕ) < (BitString.equivFin 8 (x + dx) : ℕ) ∧
      BitString.equivFin 8 (S x + S (x + dx)) = dy}
  have hddt_half : ∀ dy : BitString 8,
      ddtEntry S dx dy = 2 * halfCnt (BitString.equivFin 8 dy) := by
    intro dy
    rw [ddtEntry_eq_card]
    let A : Finset (BitString 8) := Finset.univ.filter fun x ↦
      S x + S (x + dx) = dy ∧ (BitString.equivFin 8 x : ℕ) < (BitString.equivFin 8 (x + dx) : ℕ)
    let B : Finset (BitString 8) := Finset.univ.filter fun x ↦
      S x + S (x + dx) = dy ∧ (BitString.equivFin 8 (x + dx) : ℕ) < (BitString.equivFin 8 x : ℕ)
    have hunion : ({x : BitString 8 | S x + S (x + dx) = dy} : Finset (BitString 8)) = A ∪ B := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, A, B]
      constructor
      · intro h
        have hne : (BitString.equivFin 8 x : ℕ) ≠ (BitString.equivFin 8 (x + dx) : ℕ) := by
          intro heq
          have hx : x = x + dx := (BitString.equivFin 8).injective (Fin.ext heq)
          have h0 : dx = 0 := by
            have := congrArg (fun z ↦ x + z) hx
            simpa [BitString.add_self, BitString.add_cancel_left] using this.symm
          exact hdx h0
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hxA hxB
      omega
    have hcardAB : A.card = B.card := by
      refine Finset.card_bij (fun x _ ↦ x + dx) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hx ⊢
        rw [BitString.add_cancel_right, add_comm (S (x + dx)) (S x)]
        exact hx
      · intro x₁ _ x₂ _ heq
        have := congrArg (fun z ↦ z + dx) heq
        simpa [BitString.add_cancel_right] using this
      · intro y hy
        refine ⟨y + dx, ?_, BitString.add_cancel_right y dx⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hy ⊢
        rw [BitString.add_cancel_right, add_comm (S (y + dx)) (S y)]
        exact hy
    have hcardA : A.card = halfCnt (BitString.equivFin 8 dy) := by
      dsimp only [A, halfCnt]
      refine congrArg Finset.card ?_
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_eq_iff_eq, and_comm]
    rw [hunion, Finset.card_union_of_disjoint hdisj, ← hcardAB, hcardA, two_mul]
  have hsum : (sumPow2 8 0 fun k ↦
      let k' := xor8 k (BitString.equivFin 8 dx : ℕ)
      if Nat.ble k' k then 0 else pow4096 (xor8 (getByte tbl k) (getByte tbl k'))) =
      ∑ dy : Fin (2 ^ 8), halfCnt dy * 4096 ^ dy.val := by
    rw [sumPow2_eq_sum]
    have hbij : (∑ i : Fin (2 ^ 8),
        let k' := xor8 (0 + i.val) (BitString.equivFin 8 dx : ℕ)
        if Nat.ble k' (0 + i.val) then 0
        else pow4096 (xor8 (getByte tbl (0 + i.val)) (getByte tbl k'))) =
        ∑ x : BitString 8,
          if (BitString.equivFin 8 x : ℕ) < (BitString.equivFin 8 (x + dx) : ℕ) then
            4096 ^ (BitString.equivFin 8 (S x + S (x + dx)) : ℕ)
          else 0 := by
      refine (Fintype.sum_equiv (BitString.equivFin 8) _ _ fun x ↦ ?_).symm
      simp only [Nat.zero_add]
      have hxlt := (BitString.equivFin 8 x).isLt
      have hdxlt := (BitString.equivFin 8 dx).isLt
      have hxor : xor8 (BitString.equivFin 8 x : ℕ) (BitString.equivFin 8 dx : ℕ) =
          (BitString.equivFin 8 (x + dx) : ℕ) := by
        rw [xor8_eq _ _ hxlt hdxlt, ← val_equivFin_add]
      rw [hxor]
      by_cases hlt : (BitString.equivFin 8 x : ℕ) < (BitString.equivFin 8 (x + dx) : ℕ)
      · have hble : Nat.ble (BitString.equivFin 8 (x + dx) : ℕ) (BitString.equivFin 8 x : ℕ) =
            false := by
          cases hb : Nat.ble (BitString.equivFin 8 (x + dx) : ℕ) (BitString.equivFin 8 x : ℕ)
          · rfl
          · rw [Nat.ble_eq] at hb; omega
        simp only [hlt, ↓reduceIte, hble, Bool.false_eq_true]
        rw [htbl x, htbl (x + dx), xor8_eq _ _ (BitString.equivFin 8 _).isLt
          (BitString.equivFin 8 _).isLt, ← val_equivFin_add,
          pow4096_eq _ (BitString.equivFin 8 _).isLt]
      · have hble : Nat.ble (BitString.equivFin 8 (x + dx) : ℕ) (BitString.equivFin 8 x : ℕ) =
            true := Nat.ble_eq.mpr (Nat.le_of_not_lt hlt)
        simp only [hlt, ↓reduceIte, hble]
    rw [hbij]
    have hfib : (∑ x : BitString 8,
        if (BitString.equivFin 8 x : ℕ) < (BitString.equivFin 8 (x + dx) : ℕ) then
          4096 ^ (BitString.equivFin 8 (S x + S (x + dx)) : ℕ)
        else 0) =
        ∑ dy : Fin (2 ^ 8), ∑ x ∈ Finset.univ.filter (fun x : BitString 8 ↦
            BitString.equivFin 8 (S x + S (x + dx)) = dy),
          if (BitString.equivFin 8 x : ℕ) < (BitString.equivFin 8 (x + dx) : ℕ) then
            4096 ^ dy.val
          else 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun x : BitString 8 ↦ BitString.equivFin 8 (S x + S (x + dx)))
        (t := (Finset.univ : Finset (Fin (2 ^ 8)))) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun dy _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
      have heq : BitString.equivFin 8 (S x + S (x + dx)) = dy := (Finset.mem_filter.mp hx).2
      rw [heq]
    rw [hfib]
    refine Finset.sum_congr rfl fun dy _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    refine congrArg (· * 4096 ^ dy.val) ?_
    dsimp only [halfCnt]
    refine congrArg Finset.card ?_
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  have hlt : ∀ dy : Fin (2 ^ 8), halfCnt dy < 4096 := fun dy ↦ by
    have hcard : halfCnt dy ≤ Fintype.card (BitString 8) := Finset.card_le_univ _
    have h256 : Fintype.card (BitString 8) = 256 := by simp
    omega
  change ddtRowMax S dx = 2 * maxLane12 8 _
  rw [hsum, maxLane12_eq_sup 8 le_rfl halfCnt hlt, ddtRowMax_eq_sup]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun dy _ ↦ ?_
    rw [hddt_half dy]
    exact Nat.mul_le_mul_left 2
      (Finset.le_sup (f := halfCnt) (Finset.mem_univ (BitString.equivFin 8 dy)))
  · have hle : Finset.univ.sup halfCnt ≤ (Finset.univ.sup fun dy ↦ ddtEntry S dx dy) / 2 := by
      refine Finset.sup_le fun dy _ ↦ ?_
      have h := Finset.le_sup (f := fun dy ↦ ddtEntry S dx dy)
        (Finset.mem_univ ((BitString.equivFin 8).symm dy))
      rw [hddt_half, Equiv.apply_symm_apply] at h
      omega
    omega

end Papers.arxiv_2310_05940
