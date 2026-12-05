module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Brown, "Distance between consecutive
   elements of the multiplicative group of integers modulo $n$", arXiv:2311.06873,
   https://arxiv.org/abs/2311.06873v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06873.ExtendedChecksBase
public import Papers.arxiv_2311_06873.ExtendedChecksSimd
public import Papers.arxiv_2311_06873.PrimorialGaps
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chinese Remainder Theorem Bridge for Primorial Gap Dynamic Programming

Arithmetic and Chinese Remainder Theorem bridge between `evenGapCoeff a j` (defined via coprime
residues modulo `subPrimorial a` and surviving interior even offsets in `evenMid a`) and the
prime-by-prime cleared-bit mask DP transitions over `oddPrimesLE a`, together with the bucket-width
overflow bound `< 2 ^ bucketWidth a` and the `a = 1` base case.

All definitions and theorems are verified under standard Lean axioms.
-/

namespace Papers.arxiv_2311_06873

public section

/-! ### 1. Bitwise, `Nat.ldiff`, `bitMaskAux`, and `popcountNat` helpers -/

/-- Low-`k` bits of `Nat.ldiff x y` equal `Nat.ldiff` of the low-`k` bits. -/
theorem ldiff_mod_two_pow (x y k : ℕ) :
    Nat.ldiff x y % 2 ^ k = Nat.ldiff (x % 2 ^ k) (y % 2 ^ k) := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  have htw (a b j : ℕ) : (Nat.ldiff a b).testBit j = (a.testBit j && !b.testBit j) := by
    rw [Nat.ldiff, Nat.testBit_bitwise (by decide)]
  rw [Nat.testBit_mod_two_pow, htw, htw, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < k <;> simp [hi]

/-- High bits (shifted by `k`) of `Nat.ldiff x y` equal `Nat.ldiff` of the shifted operands. -/
theorem ldiff_div_two_pow (x y k : ℕ) :
    Nat.ldiff x y / 2 ^ k = Nat.ldiff (x / 2 ^ k) (y / 2 ^ k) := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  have htw (a b j : ℕ) : (Nat.ldiff a b).testBit j = (a.testBit j && !b.testBit j) := by
    rw [Nat.ldiff, Nat.testBit_bitwise (by decide)]
  simp only [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, htw]

/-- Hamming weight of a number below `2 ^ b` is at most `b`. -/
theorem popcountNat_le_of_lt_two_pow {x b : ℕ} (hx : x < 2 ^ b) : popcountNat x ≤ b := by
  induction b generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    rw [show x = 0 by omega, popcountNat_zero]
  | succ b ih =>
    rw [popcountNat_eq]
    have hx' : x / 2 < 2 ^ b := by rw [Nat.pow_succ] at hx; omega
    have := ih hx'
    omega

/-- Hamming weight splits additively across base-`2 ^ b` digits. -/
private theorem popcountNat_two_pow_mul_add (b q r : ℕ) (hr : r < 2 ^ b) :
    popcountNat (2 ^ b * q + r) = popcountNat q + popcountNat r := by
  induction b generalizing q r with
  | zero =>
    simp only [pow_zero] at hr
    rw [show r = 0 by omega, pow_zero, Nat.one_mul, Nat.add_zero, popcountNat_zero, Nat.add_zero]
  | succ b ih =>
    have hq : 2 ^ (b + 1) * q + r = 2 * (2 ^ b * q + r / 2) + r % 2 := by
      have : 2 ^ (b + 1) * q = 2 * (2 ^ b * q) := by rw [Nat.pow_succ]; ring
      omega
    rw [hq, popcountNat_eq (2 * _ + r % 2), Nat.mul_add_mod, Nat.mod_mod,
      Nat.mul_add_div (by decide), show r % 2 / 2 = 0 by omega, Nat.add_zero,
      ih q (r / 2) (by rw [Nat.pow_succ] at hr; omega), popcountNat_eq r]
    omega

/-- Hamming weight splits additively across modulo and quotient by `2 ^ k`. -/
theorem popcountNat_mod_add_div (x k : ℕ) :
    popcountNat (x % 2 ^ k) + popcountNat (x / 2 ^ k) = popcountNat x := by
  conv_rhs =>
    rw [← Nat.div_add_mod x (2 ^ k),
      popcountNat_two_pow_mul_add k (x / 2 ^ k) (x % 2 ^ k) (Nat.mod_lt x (Nat.two_pow_pos k))]
  omega

/-- Modulo `2 ^ K` of the all-ones `(K + L)`-bit mask `2 ^ (K + L) - 1`. -/
theorem two_pow_add_sub_one_mod (K L : ℕ) : (2 ^ (K + L) - 1) % 2 ^ K = 2 ^ K - 1 := by
  have hK : 0 < 2 ^ K := Nat.two_pow_pos K
  have hL : 0 < 2 ^ L := Nat.two_pow_pos L
  have heq : 2 ^ (K + L) - 1 = 2 ^ K * (2 ^ L - 1) + (2 ^ K - 1) := by
    have hmul : 2 ^ K * (2 ^ L - 1) + 2 ^ K = 2 ^ (K + L) := by
      calc 2 ^ K * (2 ^ L - 1) + 2 ^ K = 2 ^ K * ((2 ^ L - 1) + 1) := by ring
        _ = 2 ^ K * 2 ^ L := by rw [Nat.sub_add_cancel hL]
        _ = 2 ^ (K + L) := (Nat.pow_add 2 K L).symm
    omega
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- Quotient by `2 ^ K` of the all-ones `(K + L)`-bit mask `2 ^ (K + L) - 1`. -/
theorem two_pow_add_sub_one_div (K L : ℕ) : (2 ^ (K + L) - 1) / 2 ^ K = 2 ^ L - 1 := by
  have hK : 0 < 2 ^ K := Nat.two_pow_pos K
  have hL : 0 < 2 ^ L := Nat.two_pow_pos L
  have heq : 2 ^ (K + L) - 1 = 2 ^ K * (2 ^ L - 1) + (2 ^ K - 1) := by
    have hmul : 2 ^ K * (2 ^ L - 1) + 2 ^ K = 2 ^ (K + L) := by
      calc 2 ^ K * (2 ^ L - 1) + 2 ^ K = 2 ^ K * ((2 ^ L - 1) + 1) := by ring
        _ = 2 ^ K * 2 ^ L := by rw [Nat.sub_add_cancel hL]
        _ = 2 ^ (K + L) := (Nat.pow_add 2 K L).symm
    omega
  rw [heq, Nat.mul_add_div hK, Nat.div_eq_of_lt (by omega), Nat.add_zero]

private def bitMaskAux (P : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k => (if P k then 1 else 0) + 2 * bitMaskAux P n (k + 1)

private theorem bitMaskAux_lt (P : ℕ → Bool) (n k : ℕ) : bitMaskAux P n k < 2 ^ n := by
  induction n generalizing k with
  | zero => simp [bitMaskAux]
  | succ n ih =>
    simp only [bitMaskAux, Nat.pow_succ]
    have := ih (k + 1)
    split_ifs <;> omega

private theorem testBit_bitMaskAux (P : ℕ → Bool) (n k i : ℕ) :
    (bitMaskAux P n k).testBit i = (decide (i < n) && P (k + i)) := by
  induction n generalizing k i with
  | zero => simp [bitMaskAux]
  | succ n ih =>
    simp only [bitMaskAux]
    have hre : (if P k then 1 else 0) + 2 * bitMaskAux P n (k + 1) =
        2 ^ 1 * bitMaskAux P n (k + 1) + (if P k then 1 else 0) := by ring
    rw [hre]
    cases i with
    | zero =>
      rw [Nat.testBit_two_pow_mul_add _ (by split_ifs <;> decide)]
      simp only [Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.add_zero]
      cases hPk : P k <;> simp
    | succ i =>
      rw [Nat.testBit_two_pow_mul_add _ (by split_ifs <;> decide)]
      simp only [show ¬(i + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel, ih (k + 1) i,
        Nat.succ_lt_succ_iff, Nat.add_assoc, Nat.add_comm 1 i]

private theorem popcountNat_bitMaskAux (P : ℕ → Bool) (n k : ℕ) :
    popcountNat (bitMaskAux P n k) = ((Finset.range n).filter fun i ↦ P (k + i) = true).card := by
  induction n generalizing k with
  | zero => simp [bitMaskAux, popcountNat_zero]
  | succ n ih =>
    simp only [bitMaskAux]
    have hre : (if P k then 1 else 0) + 2 * bitMaskAux P n (k + 1) =
        2 ^ 1 * bitMaskAux P n (k + 1) + (if P k then 1 else 0) := by ring
    rw [hre, popcountNat_two_pow_mul_add 1 _ _ (by split_ifs <;> decide), ih (k + 1)]
    conv_rhs => rw [Finset.card_filter, Finset.sum_range_succ']
    rw [Finset.card_filter, Nat.add_zero]
    have hpc : popcountNat (if P k then 1 else 0) = if P k = true then 1 else 0 := by
      cases hPk : P k
      · simp [popcountNat_zero]
      · simp [popcountNat_eq 1, popcountNat_zero]
    rw [hpc]
    refine congrArg (· + if P k = true then 1 else 0) ?_
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_assoc, Nat.add_comm 1 i]

/-! ### 2. `oddPrimesLE`, `subPrimorial`, and `bucketWidth` -/

/-- `oddPrimesLE a` has no duplicate primes. -/
theorem oddPrimesLE_nodup (a : ℕ) : (oddPrimesLE a).Nodup := by
  rw [oddPrimesLE_def]
  exact List.nodup_range.filter _

/-- Membership characterization for `oddPrimesLE a`. -/
theorem mem_oddPrimesLE_iff {a q : ℕ} : q ∈ oddPrimesLE a ↔ 3 ≤ q ∧ q ≤ a ∧ q.Prime := by
  rw [oddPrimesLE_def, List.mem_filter, List.mem_range]
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, by omega, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨by omega, h1, h3⟩⟩

/-- Combined nodup and odd-prime specification for `oddPrimesLE a`. -/
theorem oddPrimesLE_spec (a : ℕ) :
    (oddPrimesLE a).Nodup ∧ ∀ q ∈ oddPrimesLE a, 3 ≤ q ∧ q.Prime :=
  ⟨oddPrimesLE_nodup a, fun _ hq ↦
    let h := mem_oddPrimesLE_iff.mp hq
    ⟨h.1, h.2.2⟩⟩

/-- `oddPrimesLE a` is empty when `a ≤ 2`. -/
theorem oddPrimesLE_eq_nil_of_le_two {a : ℕ} (ha : a ≤ 2) : oddPrimesLE a = [] := by
  by_contra h
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ h
  rw [mem_oddPrimesLE_iff] at hq
  omega

/-- For `a ≥ 2`, `subPrimorial a` equals `2 * (oddPrimesLE a).prod`. -/
theorem two_mul_oddPrimesLE_prod {a : ℕ} (ha : 2 ≤ a) :
    2 * (oddPrimesLE a).prod = subPrimorial a := by
  rw [subPrimorial_def]
  let S : Finset ℕ := (Finset.Iic a).filter Nat.Prime
  have h2 : 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ha, Nat.prime_two⟩
  have hprod : (oddPrimesLE a).prod = ∏ q ∈ (oddPrimesLE a).toFinset, q := by
    simpa using (List.prod_toFinset (fun q ↦ q) (oddPrimesLE_nodup a)).symm
  rw [← Finset.mul_prod_erase S (fun q ↦ q) h2, hprod]
  refine congrArg (2 * ·) (Finset.prod_congr ?_ fun _ _ ↦ rfl)
  ext q
  simp only [List.mem_toFinset, mem_oddPrimesLE_iff, S, Finset.mem_erase, Finset.mem_filter,
    Finset.mem_Iic]
  exact ⟨fun ⟨hq3, hqa, hqp⟩ ↦ ⟨by omega, hqa, hqp⟩,
    fun ⟨hq2, hqa, hqp⟩ ↦ ⟨by have := hqp.two_le; omega, hqa, hqp⟩⟩

/-- `(oddPrimesLE a).prod ≤ subPrimorial a` for every `a : ℕ`. -/
theorem oddPrimesLE_prod_le_subPrimorial (a : ℕ) : (oddPrimesLE a).prod ≤ subPrimorial a := by
  by_cases ha : 2 ≤ a
  · rw [← two_mul_oddPrimesLE_prod ha]; omega
  · rw [oddPrimesLE_eq_nil_of_le_two (by omega), List.prod_nil]
    exact subPrimorial_pos a

/-- Every `bucketWidth a` is at least `12`. -/
theorem twelve_le_bucketWidth (a : ℕ) : 12 ≤ bucketWidth a := by
  rw [bucketWidth_def]
  split_ifs <;> omega

private theorem prod_pos_of_oddPrimes {qs : List ℕ} (hqs : ∀ q ∈ qs, 3 ≤ q ∧ q.Prime) :
    0 < qs.prod := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.prod_cons]
    have hq := (hqs q (by simp)).1
    have hrest := ih fun p hp ↦ hqs p (by simp [hp])
    exact Nat.mul_pos (by omega) hrest

private theorem coprime_two_mul_prod_of_notMem {qs : List ℕ}
    (hqs : ∀ p ∈ qs, 3 ≤ p ∧ p.Prime) {q : ℕ} (hq3 : 3 ≤ q) (hq : q.Prime) (hqnot : q ∉ qs) :
    Nat.Coprime (2 * qs.prod) q := by
  refine Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)) ?_
  induction qs with
  | nil => simp
  | cons p qs ih =>
    simp only [List.prod_cons]
    have hp := hqs p (by simp)
    have hne : p ≠ q := fun heq ↦ hqnot (heq ▸ by simp)
    exact Nat.Coprime.mul_left ((Nat.coprime_primes hp.2 hq).mpr hne)
      (ih (fun r hr ↦ hqs r (by simp [hr])) (fun hmem ↦ hqnot (by simp [hmem])))

/-- If `(oddPrimesLE a).reverse = qLast :: revInit`, then `revInit.reverse` is a nodup
odd-prime prefix of `oddPrimesLE a` excluding the odd prime `qLast`. -/
theorem oddPrimesLE_reverse_cons_spec {a qLast : ℕ} {revInit : List ℕ}
    (hrev : (oddPrimesLE a).reverse = qLast :: revInit) :
    revInit.reverse ++ [qLast] = oddPrimesLE a ∧ revInit.reverse <+: oddPrimesLE a ∧
      revInit.reverse.Nodup ∧ (∀ p ∈ revInit.reverse, 3 ≤ p ∧ p.Prime) ∧
      3 ≤ qLast ∧ qLast.Prime ∧ qLast ∉ revInit.reverse := by
  have happ : revInit.reverse ++ [qLast] = oddPrimesLE a := by
    have h := congrArg List.reverse hrev
    simpa using h.symm
  have hnd : (revInit.reverse ++ [qLast]).Nodup := happ ▸ oddPrimesLE_nodup a
  rw [List.nodup_append] at hnd
  have hall : ∀ p ∈ revInit.reverse ++ [qLast], 3 ≤ p ∧ p.Prime := happ ▸ (oddPrimesLE_spec a).2
  have hq : 3 ≤ qLast ∧ qLast.Prime := hall qLast (by simp)
  exact ⟨happ, ⟨[qLast], happ⟩, hnd.1, fun p hp ↦ hall p (by simp [hp]), hq.1, hq.2,
    fun hmem ↦ hnd.2.2 qLast hmem qLast (by simp) rfl⟩

/-! ### 3. `clearedMask` and `survMask` -/

private theorem clearedMaskAux_mul (q r n m2 p c : ℕ) :
    clearedMaskAux q r n m2 (p * c) = p * clearedMaskAux q r n m2 c := by
  induction n generalizing m2 c with
  | zero => simp [clearedMaskAux_zero]
  | succ n ih =>
    rw [clearedMaskAux_succ, clearedMaskAux_succ, Nat.mul_assoc p c 2, ih (m2 + 2) (c * 2)]
    split_ifs <;> ring

private theorem clearedMaskAux_one_lt (q r n m2 : ℕ) :
    clearedMaskAux q r n m2 1 < 2 ^ n := by
  induction n generalizing m2 with
  | zero => simp [clearedMaskAux_zero]
  | succ n ih =>
    rw [clearedMaskAux_succ, show (1 : ℕ) * 2 = 2 * 1 from rfl, clearedMaskAux_mul, Nat.pow_succ]
    have := ih (m2 + 2)
    split_ifs <;> omega

private theorem testBit_clearedMaskAux_one (q r n m2 i : ℕ) :
    (clearedMaskAux q r n m2 1).testBit i =
      (decide (i < n) && decide ((r + (m2 + 2 * i)) % q = 0)) := by
  induction n generalizing m2 i with
  | zero => simp [clearedMaskAux_zero]
  | succ n ih =>
    rw [clearedMaskAux_succ, show (1 : ℕ) * 2 = 2 * 1 from rfl, clearedMaskAux_mul]
    have hre : (if (r + m2) % q == 0 then 1 else 0) + 2 * clearedMaskAux q r n (m2 + 2) 1 =
        2 ^ 1 * clearedMaskAux q r n (m2 + 2) 1 + (if (r + m2) % q == 0 then 1 else 0) := by
      ring
    rw [hre]
    cases i with
    | zero =>
      rw [Nat.testBit_two_pow_mul_add _ (by split_ifs <;> decide)]
      simp only [Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.mul_zero, Nat.add_zero]
      by_cases h0 : (r + m2) % q = 0 <;> simp [h0]
    | succ i =>
      rw [Nat.testBit_two_pow_mul_add _ (by split_ifs <;> decide)]
      simp only [show ¬(i + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel, ih (m2 + 2) i,
        Nat.succ_lt_succ_iff]
      rw [show m2 + 2 + 2 * i = m2 + 2 * (i + 1) by ring]

/-- `clearedMask a q r` uses at most `a - 1` bits. -/
theorem clearedMask_lt (a q r : ℕ) : clearedMask a q r < 2 ^ (a - 1) := by
  rw [clearedMask_def]
  exact clearedMaskAux_one_lt q r (a - 1) 2

/-- Bit `i` of `clearedMask a q r` is set iff `i < a - 1` and `q ∣ r + 2 * (i + 1)`. -/
theorem testBit_clearedMask (a q r i : ℕ) :
    (clearedMask a q r).testBit i =
      (decide (i < a - 1) && decide ((r + 2 * (i + 1)) % q = 0)) := by
  rw [clearedMask_def, testBit_clearedMaskAux_one, show 2 + 2 * i = 2 * (i + 1) by ring]

/-- Bitmask of indices `i < a - 1` whose shifted offset `x + 2 * (i + 1)` is coprime to
`2 * qs.prod`. -/
def survMask (a : ℕ) (qs : List ℕ) (x : ℕ) : ℕ :=
  bitMaskAux (fun i ↦ decide (Nat.Coprime (x + 2 * (i + 1)) (2 * qs.prod))) (a - 1) 0

private theorem survMask_def (a : ℕ) (qs : List ℕ) (x : ℕ) :
    survMask a qs x =
      bitMaskAux (fun i ↦ decide (Nat.Coprime (x + 2 * (i + 1)) (2 * qs.prod))) (a - 1) 0 := by
  rfl

/-- `survMask a qs x` is strictly below `2 ^ (a - 1)`. -/
theorem survMask_lt (a : ℕ) (qs : List ℕ) (x : ℕ) : survMask a qs x < 2 ^ (a - 1) := by
  rw [survMask_def]
  exact bitMaskAux_lt _ _ _

/-- Bit `i` of `survMask a qs x` is set iff `i < a - 1` and `x + 2 * (i + 1)` is coprime to
`2 * qs.prod`. -/
theorem testBit_survMask (a : ℕ) (qs : List ℕ) (x i : ℕ) :
    (survMask a qs x).testBit i =
      (decide (i < a - 1) && decide (Nat.Coprime (x + 2 * (i + 1)) (2 * qs.prod))) := by
  rw [survMask_def, testBit_bitMaskAux, Nat.zero_add]

private theorem coprime_prime_iff_mod_ne_zero {q n : ℕ} (hq : q.Prime) :
    Nat.Coprime n q ↔ n % q ≠ 0 := by
  rw [Nat.coprime_comm, hq.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]

private theorem coprime_mod_left_iff {x m : ℕ} : Nat.Coprime (x % m) m ↔ Nat.Coprime x m := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec m x, Nat.gcd_comm]

private theorem coprime_add_mod_left_iff {x c m : ℕ} :
    Nat.Coprime (x % m + c) m ↔ Nat.Coprime (x + c) m := by
  rw [← coprime_mod_left_iff, Nat.mod_add_mod, coprime_mod_left_iff]

/-- For `x` coprime to `2`, `survMask a [] x` is the all-ones `(a - 1)`-bit mask. -/
theorem survMask_nil_of_coprime_two {a x : ℕ} (hx : Nat.Coprime x 2) :
    survMask a [] x = 2 ^ (a - 1) - 1 := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [testBit_survMask, Nat.testBit_two_pow_sub_one, List.prod_nil, Nat.mul_one]
  by_cases hi : i < a - 1
  · have hxmod : (x + 2 * (i + 1)) % 2 ≠ 0 := by
      rw [Nat.add_mul_mod_self_left]
      exact (coprime_prime_iff_mod_ne_zero Nat.prime_two).mp hx
    have hcop : Nat.Coprime (x + 2 * (i + 1)) 2 :=
      (coprime_prime_iff_mod_ne_zero Nat.prime_two).mpr hxmod
    rw [decide_eq_true hi, decide_eq_true hcop]
    rfl
  · simp [hi]

/-- Appending a prime `q` to `qs` updates `survMask` by clearing `clearedMask a q (x % q)`. -/
theorem survMask_append_singleton {a : ℕ} {qs : List ℕ} {q x : ℕ} (hq : q.Prime) :
    survMask a (qs ++ [q]) x =
      Nat.ldiff (survMask a qs (x % (2 * qs.prod))) (clearedMask a q (x % q)) := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.ldiff, Nat.testBit_bitwise (by decide), testBit_survMask, testBit_survMask,
    testBit_clearedMask]
  by_cases hi : i < a - 1
  · simp only [hi, decide_true, Bool.true_and, List.prod_append, List.prod_singleton,
      ← Nat.mul_assoc]
    have hmul : Nat.Coprime (x + 2 * (i + 1)) (2 * qs.prod * q) ↔
        Nat.Coprime (x % (2 * qs.prod) + 2 * (i + 1)) (2 * qs.prod) ∧
        (x % q + 2 * (i + 1)) % q ≠ 0 := by
      rw [Nat.coprime_mul_iff_right, coprime_add_mod_left_iff, coprime_prime_iff_mod_ne_zero hq,
        Nat.mod_add_mod]
    by_cases h1 : Nat.Coprime (x % (2 * qs.prod) + 2 * (i + 1)) (2 * qs.prod) <;>
      by_cases h2 : (x % q + 2 * (i + 1)) % q = 0 <;>
      simp [hmul, h1, h2]
  · simp [hi]

/-- For `2 ≤ a`, `popcountNat (survMask a (oddPrimesLE a) x)` counts the interior even offsets in
`evenMid a` coprime to `subPrimorial a` after shifting by `x`. -/
theorem popcountNat_survMask {a : ℕ} (ha : 2 ≤ a) (x : ℕ) :
    popcountNat (survMask a (oddPrimesLE a) x) =
      ((evenMid a).filter fun y ↦ Nat.Coprime (x + y) (subPrimorial a)).card := by
  rw [survMask_def, popcountNat_bitMaskAux]
  simp only [Nat.zero_add, decide_eq_true_eq, two_mul_oddPrimesLE_prod ha]
  refine Finset.card_bij (fun i _ ↦ 2 * (i + 1)) ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hir, hic⟩
    rw [Finset.mem_range] at hir
    exact Finset.mem_filter.mpr
      ⟨mem_evenMid_iff.mpr ⟨even_two_mul _, by omega, by omega⟩, hic⟩
  · intro _ _ _ _ h
    omega
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyMid, hyc⟩
    rcases mem_evenMid_iff.mp hyMid with ⟨⟨k, hk⟩, hy0, hy2a⟩
    have hy2k : y = 2 * k := by omega
    refine ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
    · rw [show k - 1 + 1 = k by omega, ← hy2k]
      exact hyc
    · rw [show k - 1 + 1 = k by omega, ← hy2k]

/-! ### 4. `survivingMaskCount`, `totalValidCount`, and CRT bridge -/

/-- Number of residues `x < 2 * qs.prod` coprime (along with `x + 2 * a`) to `2 * qs.prod` whose
surviving bitmask `survMask a qs x` splits into `(hi, lo)` at `2 ^ K`. -/
def survivingMaskCount (a K : ℕ) (qs : List ℕ) (hi lo : ℕ) : ℕ :=
  ((Finset.range (2 * qs.prod)).filter fun x ↦
    Nat.Coprime x (2 * qs.prod) ∧ Nat.Coprime (x + 2 * a) (2 * qs.prod) ∧
    survMask a qs x % 2 ^ K = hi ∧ survMask a qs x / 2 ^ K = lo).card

/-- Definitional unfolding of `survivingMaskCount`. -/
theorem survivingMaskCount_def (a K : ℕ) (qs : List ℕ) (hi lo : ℕ) :
    survivingMaskCount a K qs hi lo =
      ((Finset.range (2 * qs.prod)).filter fun x ↦
        Nat.Coprime x (2 * qs.prod) ∧ Nat.Coprime (x + 2 * a) (2 * qs.prod) ∧
        survMask a qs x % 2 ^ K = hi ∧ survMask a qs x / 2 ^ K = lo).card := by rfl

/-- Total number of residues `x < 2 * qs.prod` with `x` and `x + 2 * a` coprime to `2 * qs.prod`.
-/
def totalValidCount (a : ℕ) (qs : List ℕ) : ℕ :=
  ((Finset.range (2 * qs.prod)).filter fun x ↦
    Nat.Coprime x (2 * qs.prod) ∧ Nat.Coprime (x + 2 * a) (2 * qs.prod)).card

/-- Definitional unfolding of `totalValidCount`. -/
theorem totalValidCount_def (a : ℕ) (qs : List ℕ) :
    totalValidCount a qs =
      ((Finset.range (2 * qs.prod)).filter fun x ↦
        Nat.Coprime x (2 * qs.prod) ∧ Nat.Coprime (x + 2 * a) (2 * qs.prod)).card := by rfl

/-- Summing `survivingMaskCount a K qs hi lo` over `(hi, lo) ∈ range (2 ^ K) × range (2 ^ L)`
equals `totalValidCount a qs` whenever `K + L = a - 1`. -/
theorem sum_survivingMaskCount_eq_totalValidCount {a K L : ℕ} (qs : List ℕ) (hKL : K + L = a - 1) :
    ∑ hi ∈ Finset.range (2 ^ K), ∑ lo ∈ Finset.range (2 ^ L),
        survivingMaskCount a K qs hi lo =
      totalValidCount a qs := by
  simp only [survivingMaskCount_def, totalValidCount_def, Finset.card_filter]
  conv_lhs =>
    arg 2; ext hi
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hlt : survMask a qs x < 2 ^ K * 2 ^ L := by
    rw [← Nat.pow_add, hKL]
    exact survMask_lt a qs x
  have hhi : survMask a qs x % 2 ^ K ∈ Finset.range (2 ^ K) :=
    Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos K))
  have hlo : survMask a qs x / 2 ^ K ∈ Finset.range (2 ^ L) :=
    Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hlt)
  rw [Finset.sum_eq_single (survMask a qs x % 2 ^ K)]
  · rw [Finset.sum_eq_single (survMask a qs x / 2 ^ K)]
    · by_cases hx : Nat.Coprime x (2 * qs.prod) ∧ Nat.Coprime (x + 2 * a) (2 * qs.prod) <;>
        simp [hx]
    · intro lo _ hne
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2 hne.symm
    · intro hn; exact absurd hlo hn
  · intro hi _ hne
    exact Finset.sum_eq_zero fun lo _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.1 hne.symm
  · intro hn; exact absurd hhi hn

/-- Base case `qs = []` for `totalValidCount`. -/
theorem totalValidCount_nil (a : ℕ) : totalValidCount a [] = 1 := by
  rw [totalValidCount_def, List.prod_nil, Nat.mul_one]
  have hfilt :
      ((Finset.range 2).filter fun x ↦ Nat.Coprime x 2 ∧ Nat.Coprime (x + 2 * a) 2) = {1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hx2, hx, _⟩
      rcases show x = 0 ∨ x = 1 by omega with rfl | rfl
      · exact absurd hx (by decide)
      · rfl
    · rintro rfl
      refine ⟨by decide, by decide, ?_⟩
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      omega
  rw [hfilt, Finset.card_singleton]

/-- Base case `qs = []` for `survivingMaskCount`. -/
theorem survivingMaskCount_nil {a K L : ℕ} (hKL : K + L = a - 1) (hi lo : ℕ) :
    survivingMaskCount a K [] hi lo = if hi = 2 ^ K - 1 ∧ lo = 2 ^ L - 1 then 1 else 0 := by
  rw [survivingMaskCount_def, List.prod_nil, Nat.mul_one]
  have hfilt :
      ((Finset.range 2).filter fun x ↦
          Nat.Coprime x 2 ∧ Nat.Coprime (x + 2 * a) 2 ∧
          survMask a [] x % 2 ^ K = hi ∧ survMask a [] x / 2 ^ K = lo) =
        if hi = 2 ^ K - 1 ∧ lo = 2 ^ L - 1 then {1} else ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    by_cases hhl : hi = 2 ^ K - 1 ∧ lo = 2 ^ L - 1
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hhl hn, Finset.mem_singleton]
      constructor
      · rintro ⟨hx2, hx, _⟩
        rcases show x = 0 ∨ x = 1 by omega with rfl | rfl
        · exact absurd hx (by decide)
        · rfl
      · rintro rfl
        refine ⟨by decide, by decide, ?_, ?_, ?_⟩
        · rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]; omega
        · rw [survMask_nil_of_coprime_two (by decide), ← hKL, two_pow_add_sub_one_mod, hhl.1]
        · rw [survMask_nil_of_coprime_two (by decide), ← hKL, two_pow_add_sub_one_div, hhl.2]
    · simp only [ite_eq_right_iff.mpr fun hp ↦ absurd hp hhl, Finset.notMem_empty, iff_false]
      rintro ⟨_, hx, _, hmod, hdiv⟩
      rw [survMask_nil_of_coprime_two hx, ← hKL] at hmod hdiv
      rw [two_pow_add_sub_one_mod] at hmod
      rw [two_pow_add_sub_one_div] at hdiv
      exact hhl ⟨hmod.symm, hdiv.symm⟩
  rw [hfilt]
  split_ifs <;> simp

private theorem crt_range_card {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n)
    (P : ℕ → Prop) [DecidablePred P] (R : ℕ → ℕ → Prop) [DecidableRel R]
    (hiff : ∀ x < m * n, P x ↔ R (x % m) (x % n)) :
    ((Finset.range (m * n)).filter P).card =
      ((Finset.range m ×ˢ Finset.range n).filter fun p ↦ R p.1 p.2).card := by
  refine Finset.card_bij (fun x _ ↦ (x % m, x % n)) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxlt, hxP⟩
    rw [Finset.mem_range] at hxlt
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hm),
        Finset.mem_range.mpr (Nat.mod_lt x hn)⟩, (hiff x hxlt).mp hxP⟩
  · intro x hx y hy hxy
    have hxlt := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hylt := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    have hmx : x ≡ y [MOD m] := congrArg Prod.fst hxy
    have hnx : x ≡ y [MOD n] := congrArg Prod.snd hxy
    have hmnx : x ≡ y [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul hmn).mp ⟨hmx, hnx⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hmnx
    exact hmnx
  · rintro ⟨a, b⟩ hab
    rcases Finset.mem_filter.mp hab with ⟨hp, hR⟩
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    rw [Finset.mem_range] at ha hb
    let c := Nat.chineseRemainder hmn a b
    have hclt : c.1 < m * n := Nat.chineseRemainder_lt_mul hmn a b hm.ne' hn.ne'
    have hcm : c.1 % m = a := Eq.trans c.2.1 (Nat.mod_eq_of_lt ha)
    have hcn : c.1 % n = b := Eq.trans c.2.2 (Nat.mod_eq_of_lt hb)
    refine ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hclt, (hiff c.1 hclt).mpr ?_⟩,
      Prod.ext hcm hcn⟩
    rwa [hcm, hcn]

private theorem validSplitMasks_sum_eq {a powK q : ℕ} (hq : q.Prime) (f : ℕ × ℕ → ℕ) :
    ((validSplitMasks a powK q).map f).sum =
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q ∧ Nat.Coprime (r + 2 * a) q),
        f (clearedMask a q r % powK, clearedMask a q r / powK) := by
  rw [validSplitMasks_def, List.map_map]
  set rList := (List.range q).filter fun r ↦ r % q != 0 && (r + 2 * a) % q != 0
  have hnd : rList.Nodup := List.nodup_range.filter _
  rw [← List.sum_toFinset _ hnd]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext r
  simp only [rList, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
    bne_iff_ne, ne_eq, Finset.mem_filter, Finset.mem_range, coprime_prime_iff_mod_ne_zero hq]

/-- Length of `validSplitMasks a powK q` equals the count of valid residues modulo a prime `q`. -/
theorem validSplitMasks_length_eq {a powK q : ℕ} (hq : q.Prime) :
    (validSplitMasks a powK q).length =
      ((Finset.range q).filter (fun r ↦ Nat.Coprime r q ∧ Nat.Coprime (r + 2 * a) q)).card := by
  rw [validSplitMasks_def, List.length_map]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext r
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne,
    ne_eq, Finset.mem_filter, Finset.mem_range, coprime_prime_iff_mod_ne_zero hq]

/-- Inductive CRT step for `survivingMaskCount` upon appending an odd prime `q ∉ qs`. -/
theorem survivingMaskCount_append_singleton {a K L : ℕ} (hKL : K + L = a - 1)
    {qs : List ℕ} (hqs : qs.Nodup ∧ ∀ p ∈ qs, 3 ≤ p ∧ p.Prime)
    {q : ℕ} (hq3 : 3 ≤ q) (hq : q.Prime) (hqnot : q ∉ qs) (hi lo : ℕ) :
    survivingMaskCount a K (qs ++ [q]) hi lo =
      ((validSplitMasks a (2 ^ K) q).map fun cm ↦
        ∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
          if Nat.ldiff hi' cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
            survivingMaskCount a K qs hi' lo'
          else 0).sum := by
  let M := 2 * qs.prod
  have hMpos : 0 < M := Nat.mul_pos (by decide) (prod_pos_of_oddPrimes hqs.2)
  have hqpos : 0 < q := by omega
  have hMq : Nat.Coprime M q := coprime_two_mul_prod_of_notMem hqs.2 hq3 hq hqnot
  have hprod : 2 * (qs ++ [q]).prod = M * q := by
    simp only [M, List.prod_append, List.prod_singleton, Nat.mul_assoc]
  rw [survivingMaskCount_def, hprod]
  have hcrt := crt_range_card hMpos hqpos hMq
    (fun x ↦ Nat.Coprime x (M * q) ∧ Nat.Coprime (x + 2 * a) (M * q) ∧
      survMask a (qs ++ [q]) x % 2 ^ K = hi ∧ survMask a (qs ++ [q]) x / 2 ^ K = lo)
    (fun x₁ r ↦ (Nat.Coprime x₁ M ∧ Nat.Coprime (x₁ + 2 * a) M) ∧
      (Nat.Coprime r q ∧ Nat.Coprime (r + 2 * a) q) ∧
      (Nat.ldiff (survMask a qs x₁) (clearedMask a q r) % 2 ^ K = hi ∧
        Nat.ldiff (survMask a qs x₁) (clearedMask a q r) / 2 ^ K = lo))
    fun x _ ↦ by
      dsimp only [M]
      have hc1 : Nat.Coprime x (2 * qs.prod * q) ↔
          Nat.Coprime x (2 * qs.prod) ∧ Nat.Coprime x q := Nat.coprime_mul_iff_right
      have hc2 : Nat.Coprime (x + 2 * a) (2 * qs.prod * q) ↔
          Nat.Coprime (x + 2 * a) (2 * qs.prod) ∧ Nat.Coprime (x + 2 * a) q :=
        Nat.coprime_mul_iff_right
      rw [hc1, hc2, coprime_mod_left_iff (m := 2 * qs.prod), coprime_mod_left_iff (m := q),
        coprime_add_mod_left_iff (m := 2 * qs.prod), coprime_add_mod_left_iff (m := q),
        survMask_append_singleton hq]
      tauto
  rw [hcrt, validSplitMasks_sum_eq hq, Finset.card_filter, Finset.sum_product_right,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : Nat.Coprime r q ∧ Nat.Coprime (r + 2 * a) q
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hr hn]
    simp only [survivingMaskCount_def, Finset.card_filter]
    have hpush (hi' lo' : ℕ) :
        (if Nat.ldiff hi' (clearedMask a q r % 2 ^ K) == hi ∧
            Nat.ldiff lo' (clearedMask a q r / 2 ^ K) == lo then
          ∑ x₁ ∈ Finset.range (2 * qs.prod),
            if Nat.Coprime x₁ (2 * qs.prod) ∧ Nat.Coprime (x₁ + 2 * a) (2 * qs.prod) ∧
                survMask a qs x₁ % 2 ^ K = hi' ∧ survMask a qs x₁ / 2 ^ K = lo' then
              1 else 0
        else 0) =
          ∑ x₁ ∈ Finset.range (2 * qs.prod),
            if (Nat.ldiff hi' (clearedMask a q r % 2 ^ K) == hi ∧
                  Nat.ldiff lo' (clearedMask a q r / 2 ^ K) == lo) ∧
                Nat.Coprime x₁ (2 * qs.prod) ∧ Nat.Coprime (x₁ + 2 * a) (2 * qs.prod) ∧
                survMask a qs x₁ % 2 ^ K = hi' ∧ survMask a qs x₁ / 2 ^ K = lo' then
              1 else 0 := by
      by_cases h : Nat.ldiff hi' (clearedMask a q r % 2 ^ K) == hi ∧
          Nat.ldiff lo' (clearedMask a q r / 2 ^ K) == lo
      · simp only [h, true_and, ↓reduceIte]
      · simp only [h, false_and, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [hpush]
    have hswap :
        (∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
            ∑ x₁ ∈ Finset.range (2 * qs.prod),
              if (Nat.ldiff hi' (clearedMask a q r % 2 ^ K) == hi ∧
                    Nat.ldiff lo' (clearedMask a q r / 2 ^ K) == lo) ∧
                  Nat.Coprime x₁ (2 * qs.prod) ∧ Nat.Coprime (x₁ + 2 * a) (2 * qs.prod) ∧
                  survMask a qs x₁ % 2 ^ K = hi' ∧ survMask a qs x₁ / 2 ^ K = lo' then
                1 else 0) =
          ∑ x₁ ∈ Finset.range (2 * qs.prod), ∑ hi' ∈ Finset.range (2 ^ K),
            ∑ lo' ∈ Finset.range (2 ^ L),
              if (Nat.ldiff hi' (clearedMask a q r % 2 ^ K) == hi ∧
                    Nat.ldiff lo' (clearedMask a q r / 2 ^ K) == lo) ∧
                  Nat.Coprime x₁ (2 * qs.prod) ∧ Nat.Coprime (x₁ + 2 * a) (2 * qs.prod) ∧
                  survMask a qs x₁ % 2 ^ K = hi' ∧ survMask a qs x₁ / 2 ^ K = lo' then
                1 else 0 := by
      have hinner (hi' : ℕ) :
          (∑ lo' ∈ Finset.range (2 ^ L), ∑ x₁ ∈ Finset.range (2 * qs.prod),
              if (Nat.ldiff hi' (clearedMask a q r % 2 ^ K) == hi ∧
                    Nat.ldiff lo' (clearedMask a q r / 2 ^ K) == lo) ∧
                  Nat.Coprime x₁ (2 * qs.prod) ∧ Nat.Coprime (x₁ + 2 * a) (2 * qs.prod) ∧
                  survMask a qs x₁ % 2 ^ K = hi' ∧ survMask a qs x₁ / 2 ^ K = lo' then
                1 else 0) =
            ∑ x₁ ∈ Finset.range (2 * qs.prod), ∑ lo' ∈ Finset.range (2 ^ L),
              if (Nat.ldiff hi' (clearedMask a q r % 2 ^ K) == hi ∧
                    Nat.ldiff lo' (clearedMask a q r / 2 ^ K) == lo) ∧
                  Nat.Coprime x₁ (2 * qs.prod) ∧ Nat.Coprime (x₁ + 2 * a) (2 * qs.prod) ∧
                  survMask a qs x₁ % 2 ^ K = hi' ∧ survMask a qs x₁ / 2 ^ K = lo' then
                1 else 0 :=
        Finset.sum_comm
      simp_rw [hinner]
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    have hlt : survMask a qs x₁ < 2 ^ K * 2 ^ L := by
      rw [← Nat.pow_add, hKL]
      exact survMask_lt a qs x₁
    let hi₁ := survMask a qs x₁ % 2 ^ K
    let lo₁ := survMask a qs x₁ / 2 ^ K
    have hhi₁ : hi₁ ∈ Finset.range (2 ^ K) :=
      Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos K))
    have hlo₁ : lo₁ ∈ Finset.range (2 ^ L) :=
      Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hlt)
    symm
    rw [Finset.sum_eq_single hi₁]
    · rw [Finset.sum_eq_single lo₁]
      · simp only [hi₁, lo₁, M, ← ldiff_mod_two_pow, ← ldiff_div_two_pow, beq_iff_eq]
        by_cases hx₁ : Nat.Coprime x₁ (2 * qs.prod) ∧ Nat.Coprime (x₁ + 2 * a) (2 * qs.prod)
        · by_cases hld :
              Nat.ldiff (survMask a qs x₁) (clearedMask a q r) % 2 ^ K = hi ∧
                Nat.ldiff (survMask a qs x₁) (clearedMask a q r) / 2 ^ K = lo
          · rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hld, hx₁.1, hx₁.2, trivial, trivial⟩ hn,
              ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hx₁, hr, hld⟩ hn]
          · simp [hld]
        · simp [hx₁]
      · intro lo' _ hne
        exact ite_eq_right_iff.mpr fun h' ↦ absurd h'.2.2.2.2 hne.symm
      · intro hn; exact absurd hlo₁ hn
    · intro hi' _ hne
      exact Finset.sum_eq_zero fun lo' _ ↦
        ite_eq_right_iff.mpr fun h' ↦ absurd h'.2.2.2.1 hne.symm
    · intro hn; exact absurd hhi₁ hn
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hr]
    exact Finset.sum_eq_zero fun x₁ _ ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h'.2.1 hr

/-- Inductive CRT product rule for `totalValidCount` upon appending an odd prime `q ∉ qs`. -/
theorem totalValidCount_append_singleton {a powK : ℕ}
    {qs : List ℕ} (hqs : qs.Nodup ∧ ∀ p ∈ qs, 3 ≤ p ∧ p.Prime)
    {q : ℕ} (hq3 : 3 ≤ q) (hq : q.Prime) (hqnot : q ∉ qs) :
    totalValidCount a (qs ++ [q]) = (validSplitMasks a powK q).length * totalValidCount a qs := by
  let M := 2 * qs.prod
  have hMpos : 0 < M := Nat.mul_pos (by decide) (prod_pos_of_oddPrimes hqs.2)
  have hqpos : 0 < q := by omega
  have hMq : Nat.Coprime M q := coprime_two_mul_prod_of_notMem hqs.2 hq3 hq hqnot
  have hprod : 2 * (qs ++ [q]).prod = M * q := by
    simp only [M, List.prod_append, List.prod_singleton, Nat.mul_assoc]
  rw [totalValidCount_def, hprod]
  have hcrt := crt_range_card hMpos hqpos hMq
    (fun x ↦ Nat.Coprime x (M * q) ∧ Nat.Coprime (x + 2 * a) (M * q))
    (fun x₁ r ↦ (Nat.Coprime x₁ M ∧ Nat.Coprime (x₁ + 2 * a) M) ∧
      (Nat.Coprime r q ∧ Nat.Coprime (r + 2 * a) q))
    fun x _ ↦ by
      dsimp only [M]
      have hc1 : Nat.Coprime x (2 * qs.prod * q) ↔
          Nat.Coprime x (2 * qs.prod) ∧ Nat.Coprime x q := Nat.coprime_mul_iff_right
      have hc2 : Nat.Coprime (x + 2 * a) (2 * qs.prod * q) ↔
          Nat.Coprime (x + 2 * a) (2 * qs.prod) ∧ Nat.Coprime (x + 2 * a) q :=
        Nat.coprime_mul_iff_right
      rw [hc1, hc2, coprime_mod_left_iff (m := 2 * qs.prod), coprime_mod_left_iff (m := q),
        coprime_add_mod_left_iff (m := 2 * qs.prod), coprime_add_mod_left_iff (m := q)]
      tauto
  rw [hcrt]
  have hprodSet :
      ((Finset.range M ×ˢ Finset.range q).filter fun p ↦
          (Nat.Coprime p.1 M ∧ Nat.Coprime (p.1 + 2 * a) M) ∧
          (Nat.Coprime p.2 q ∧ Nat.Coprime (p.2 + 2 * a) q)) =
        ((Finset.range M).filter fun x₁ ↦ Nat.Coprime x₁ M ∧ Nat.Coprime (x₁ + 2 * a) M) ×ˢ
          ((Finset.range q).filter fun r ↦ Nat.Coprime r q ∧ Nat.Coprime (r + 2 * a) q) := by
    ext ⟨x₁, r⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  rw [hprodSet, Finset.card_product, Nat.mul_comm, validSplitMasks_length_eq hq,
    totalValidCount_def]

/-! ### 5. Overflow bound `< 2 ^ bucketWidth a` -/

/-- For every `q ≥ 3`, `validSplitMasks a powK q` has length at least `1`. -/
theorem one_le_validSplitMasks_length (a powK : ℕ) {q : ℕ} (hq3 : 3 ≤ q) :
    1 ≤ (validSplitMasks a powK q).length := by
  rw [validSplitMasks_def, List.length_map, Nat.succ_le_iff, List.length_pos_iff_exists_mem]
  have h1q : 1 % q ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h2q : 2 % q ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  by_cases h1 : (1 + 2 * a) % q = 0
  · refine ⟨2, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩⟩
    have h2n : (2 + 2 * a) % q ≠ 0 := by
      intro h2
      have hd1 : q ∣ 1 + 2 * a := Nat.dvd_of_mod_eq_zero h1
      have hd2 : q ∣ 2 + 2 * a := Nat.dvd_of_mod_eq_zero h2
      have hdsub := Nat.dvd_sub hd2 hd1
      rw [show 2 + 2 * a - (1 + 2 * a) = 1 by omega] at hdsub
      exact absurd (Nat.le_of_dvd (by decide) hdsub) (by omega)
    simp [h2q, h2n]
  · refine ⟨1, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩⟩
    simp [h1q, h1]

/-- Appending additional odd primes does not decrease `totalValidCount`. -/
theorem totalValidCount_le_append {a : ℕ} {qs₁ qs₂ : List ℕ}
    (hnd : (qs₁ ++ qs₂).Nodup) (hp : ∀ q ∈ qs₁ ++ qs₂, 3 ≤ q ∧ q.Prime) :
    totalValidCount a qs₁ ≤ totalValidCount a (qs₁ ++ qs₂) := by
  induction qs₂ generalizing qs₁ with
  | nil => simp
  | cons q qs₂ ih =>
    have hnd1 : ((qs₁ ++ [q]) ++ qs₂).Nodup := by simpa [List.append_assoc] using hnd
    have hp1 : ∀ p ∈ (qs₁ ++ [q]) ++ qs₂, 3 ≤ p ∧ p.Prime := by
      simpa [List.append_assoc] using hp
    have hqs_nd : (qs₁ ++ [q]).Nodup := (List.nodup_append.mp hnd1).1
    rw [List.nodup_append] at hqs_nd
    have hqspec : 3 ≤ q ∧ q.Prime := hp q (by simp)
    have hqnot : q ∉ qs₁ := fun hm ↦ hqs_nd.2.2 q hm q (by simp) rfl
    have hstep : totalValidCount a qs₁ ≤ totalValidCount a (qs₁ ++ [q]) := by
      rw [totalValidCount_append_singleton (powK := 1)
        ⟨hqs_nd.1, fun p hm ↦ hp p (by simp [hm])⟩ hqspec.1 hqspec.2 hqnot]
      exact Nat.le_mul_of_pos_left _ (one_le_validSplitMasks_length a 1 hqspec.1)
    exact hstep.trans (by
      simpa [List.append_assoc] using ih hnd1 hp1)

private def validProdBound (a : ℕ) (qs : List ℕ) : ℕ :=
  (qs.map fun q ↦ ((List.range q).filter fun r ↦ r % q != 0 && (r + 2 * a) % q != 0).length).prod

private theorem totalValidCount_eq_validProdBound {a : ℕ} {qs : List ℕ}
    (hnd : qs.Nodup) (hp : ∀ q ∈ qs, 3 ≤ q ∧ q.Prime) :
    totalValidCount a qs = validProdBound a qs := by
  induction qs using List.reverseRecOn with
  | nil => simp [totalValidCount_nil, validProdBound]
  | append_singleton qs q ih =>
    have hnd' := List.nodup_append.mp hnd
    have hqspec : 3 ≤ q ∧ q.Prime := hp q (by simp)
    have hqnot : q ∉ qs := fun hm ↦ hnd'.2.2 q hm q (by simp) rfl
    have hpqs : ∀ p ∈ qs, 3 ≤ p ∧ p.Prime := fun p hm ↦ hp p (by simp [hm])
    rw [totalValidCount_append_singleton (powK := 1) ⟨hnd'.1, hpqs⟩ hqspec.1 hqspec.2 hqnot,
      ih hnd'.1 hpqs, validSplitMasks_def, List.length_map, validProdBound, validProdBound,
      List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, Nat.mul_comm]

private theorem validProdBound_le_prod (a : ℕ) (qs : List ℕ) :
    validProdBound a qs ≤ qs.prod := by
  induction qs with
  | nil => simp [validProdBound]
  | cons q qs ih =>
    simp only [validProdBound, List.map_cons, List.prod_cons] at ih ⊢
    have hle : ((List.range q).filter fun r ↦ r % q != 0 && (r + 2 * a) % q != 0).length ≤ q :=
      (List.length_filter_le _ _).trans_eq (List.length_range)
    exact Nat.mul_le_mul hle ih

private theorem validProdBound_le_twenty_five :
    ∀ a ∈ Finset.Icc 2 25, validProdBound a (oddPrimesLE a) < 2 ^ bucketWidth a := by
  decide

/-- For every `a : ℕ`, `totalValidCount a (oddPrimesLE a) < 2 ^ bucketWidth a`. -/
theorem totalValidCount_oddPrimesLE_lt_two_pow_bucketWidth (a : ℕ) :
    totalValidCount a (oddPrimesLE a) < 2 ^ bucketWidth a := by
  rw [totalValidCount_eq_validProdBound (oddPrimesLE_nodup a) (oddPrimesLE_spec a).2]
  by_cases ha1 : a ≤ 1
  · rw [oddPrimesLE_eq_nil_of_le_two (by omega), validProdBound, List.map_nil, List.prod_nil]
    have hW := twelve_le_bucketWidth a
    exact lt_of_lt_of_le (by decide : 1 < 2 ^ 12) (Nat.pow_le_pow_right (by decide) hW)
  · by_cases ha25 : a ≤ 25
    · exact validProdBound_le_twenty_five a (Finset.mem_Icc.mpr ⟨by omega, ha25⟩)
    · have ha26 : 26 ≤ a := by omega
      have hW : bucketWidth a = 2 * a + 2 := by
        rw [bucketWidth_def]
        simp [show ¬(a ≤ 16) by omega, show ¬(a ≤ 22) by omega, show ¬(a ≤ 25) by omega]
      calc validProdBound a (oddPrimesLE a)
          ≤ (oddPrimesLE a).prod := validProdBound_le_prod a (oddPrimesLE a)
        _ ≤ subPrimorial a := oddPrimesLE_prod_le_subPrimorial a
        _ = primorial a := subPrimorial_eq_primorial a
        _ ≤ 4 ^ a := primorial_le_four_pow a
        _ = 2 ^ (2 * a) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_mul]
        _ < 2 ^ (2 * a + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
        _ = 2 ^ bucketWidth a := by rw [hW]

/-- Every prefix `qs` of `oddPrimesLE a` satisfies `totalValidCount a qs < 2 ^ bucketWidth a`. -/
theorem totalValidCount_prefix_lt_two_pow_bucketWidth {a : ℕ} {qs : List ℕ}
    (hpref : qs <+: oddPrimesLE a) : totalValidCount a qs < 2 ^ bucketWidth a := by
  rcases hpref with ⟨tail, htail⟩
  have hle : totalValidCount a qs ≤ totalValidCount a (qs ++ tail) :=
    totalValidCount_le_append (htail ▸ oddPrimesLE_nodup a) (htail ▸ (oddPrimesLE_spec a).2)
  rw [htail] at hle
  exact lt_of_le_of_lt hle (totalValidCount_oddPrimesLE_lt_two_pow_bucketWidth a)

/-! ### 6. Exact identity with `evenGapCoeff a j` and `a = 1` base case -/

/-- Exact representation of `evenGapCoeff a j` (for `2 ≤ a` and `K + L = a - 1`) in terms of
`survivingMaskCount a K (oddPrimesLE a)`. -/
theorem evenGapCoeff_eq_sum_survivingMaskCount {a K L j : ℕ} (ha : 2 ≤ a)
    (hKL : K + L = a - 1) :
    evenGapCoeff a j =
      ∑ hi ∈ Finset.range (2 ^ K), ∑ lo ∈ Finset.range (2 ^ L),
        (survivingMaskCount a K (oddPrimesLE a) hi lo : ℤ) * (-1 : ℤ) ^ j *
          ((popcountNat hi + popcountNat lo).choose j : ℤ) := by
  let qs := oddPrimesLE a
  have hprod : 2 * qs.prod = subPrimorial a := two_mul_oddPrimesLE_prod ha
  rw [evenGapCoeff_def, ← hprod, Finset.mul_sum]
  simp only [Finset.sum_filter]
  trans ∑ x ∈ Finset.range (2 * qs.prod), ∑ hi ∈ Finset.range (2 ^ K), ∑ lo ∈ Finset.range (2 ^ L),
      if Nat.Coprime x (2 * qs.prod) ∧ Nat.Coprime (x + 2 * a) (2 * qs.prod) ∧
          survMask a qs x % 2 ^ K = hi ∧ survMask a qs x / 2 ^ K = lo then
        (-1 : ℤ) ^ j * ((popcountNat hi + popcountNat lo).choose j : ℤ)
      else 0
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hlt : survMask a qs x < 2 ^ K * 2 ^ L := by
      rw [← Nat.pow_add, hKL]
      exact survMask_lt a qs x
    have hhi : survMask a qs x % 2 ^ K ∈ Finset.range (2 ^ K) :=
      Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos K))
    have hlo : survMask a qs x / 2 ^ K ∈ Finset.range (2 ^ L) :=
      Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hlt)
    symm
    rw [Finset.sum_eq_single (survMask a qs x % 2 ^ K)]
    · rw [Finset.sum_eq_single (survMask a qs x / 2 ^ K)]
      · by_cases hx : Nat.Coprime x (2 * qs.prod) ∧ Nat.Coprime (x + 2 * a) (2 * qs.prod)
        · have hcond : Nat.Coprime x (2 * qs.prod) ∧ Nat.Coprime (x + 2 * a) (2 * qs.prod) ∧
              survMask a qs x % 2 ^ K = survMask a qs x % 2 ^ K ∧
              survMask a qs x / 2 ^ K = survMask a qs x / 2 ^ K := ⟨hx.1, hx.2, rfl, rfl⟩
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn,
            ite_eq_left_iff.mpr fun hn ↦ absurd hx hn, popcountNat_mod_add_div,
            popcountNat_survMask ha x, ← hprod]
        · simp [hx]
      · intro lo _ hne
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2 hne.symm
      · intro hn; exact absurd hlo hn
    · intro hi _ hne
      exact Finset.sum_eq_zero fun lo _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.1 hne.symm
    · intro hn; exact absurd hhi hn
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun hi _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lo _ ↦ ?_
    simp only [survivingMaskCount_def, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> ring

/-- Vanishing of `evenGapCoeff a j` for `a ≤ j` when `1 ≤ a`. -/
theorem evenGapCoeff_eq_zero_of_le {a j : ℕ} (ha : 1 ≤ a) (haj : a ≤ j) :
    evenGapCoeff a j = 0 := by
  rw [evenGapCoeff_def]
  suffices hsum :
      ∑ x ∈ (Finset.range (subPrimorial a)).filter
          (fun x ↦ Nat.Coprime x (subPrimorial a) ∧ Nat.Coprime (x + 2 * a) (subPrimorial a)),
        ((((evenMid a).filter fun y ↦ Nat.Coprime (x + y) (subPrimorial a)).card).choose j : ℤ) =
      0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hle : ((evenMid a).filter fun y ↦ Nat.Coprime (x + y) (subPrimorial a)).card ≤
      (evenMid a).card := Finset.card_le_card (Finset.filter_subset _ _)
  rw [card_evenMid] at hle
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Explicit evaluation of `dpEvenGapCoeffs 1`. -/
theorem dpEvenGapCoeffs_one : dpEvenGapCoeffs 1 = [1] := by
  rw [dpEvenGapCoeffs_def, dpEvenGapHist_def]
  have hop1 : oddPrimesLE 1 = [] := oddPrimesLE_eq_nil_of_le_two (by decide)
  have hbw1 : bucketWidth 1 = 12 := by rw [bucketWidth_def]; decide
  simp only [Nat.sub_self, Nat.zero_sub, hop1, hbw1, getBitSpecs_eq_map, List.map_nil,
    initHTrie_zero, List.reverse_nil, collectByHiOnes_leaf, List.map_cons]
  rw [mergeCollapsedAtOffset_cons]
  simp only [List.take_zero, List.drop_zero, List.nil_append, List.replicate_one,
    addPackedBuckets_succ, mergeCollapsedAtOffset_nil]
  decide

/-- Base case `a = 1`: `dpEvenGapCoeff 1 j = evenGapCoeff 1 j` for all `j : ℕ`. -/
theorem dpEvenGapCoeff_one_eq_evenGapCoeff (j : ℕ) : dpEvenGapCoeff 1 j = evenGapCoeff 1 j := by
  rw [dpEvenGapCoeff_def, dpEvenGapCoeffs_one]
  cases j with
  | zero =>
    rw [evenGapCoeff_def, subPrimorial_eq_primorial, primorial_one]
    have hfilt :
        ((Finset.range 1).filter fun x ↦ Nat.Coprime x 1 ∧ Nat.Coprime (x + 2 * 1) 1) = {0} := by
      ext x; simp
    rw [hfilt, Finset.sum_singleton]
    simp
  | succ j =>
    simp [evenGapCoeff_eq_zero_of_le (a := 1) (j := j + 1) (by omega) (by omega)]

end

end Papers.arxiv_2311_06873
