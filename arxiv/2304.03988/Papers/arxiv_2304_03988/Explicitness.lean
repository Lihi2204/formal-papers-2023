module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Igor S. Sergeev, "An explicit finite $B_k$-sequence", arXiv:2304.03988 (2023-04-08 preprint),
https://arxiv.org/abs/2304.03988. Original paper copyright (c) 2023 Igor S. Sergeev, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2304_03988.DensityBounds
public import Papers.arxiv_2304_03988.PolyTimeDLog

/-!
# Polynomial-Time Explicitness of Sergeev's Finite $B_k$-Sequence

This module connects the multi-stack polynomial-time construction `sergeevRawList`
(`Papers.arxiv_2304_03988.PolyTimeDLog`) with the mathematical construction `sergeevTerm` /
`sergeevFinset` (`Papers.arxiv_2304_03988.SergeevConstruction`), proving full polynomial-time
explicitness in binary size for Igor S. Sergeev, *An explicit finite $B_k$-sequence*
(`arXiv:2304.03988`).

## Main declarations

* Bit-length and term equivalence: `bits_length_eq_clog_two_of_odd`,
  `sergeevRawBitLen_eq_sergeevBitLen`, `sergeevRawBitLen_zero_right`, `sergeevBitLen_zero_right`,
  `sergeevRawTerm_zero_right`, `sergeevTerm_zero_right`, `sergeevRawTerm_eq_sergeevTerm`.
* Canonical sequence lists: `sergeevList`, `sergeevList_def`, `sergeevList_zero`,
  `length_sergeevList`, `sergeevList_toFinset`, `mem_sergeevList_iff`, `sergeevList_nodup`,
  `sergeevRawList_eq_sergeevList`, `intSergeevList`, `intSergeevList_def`, `intSergeevList_zero`,
  `length_intSergeevList`, `intSergeevList_toFinset`, `mem_intSergeevList_iff`,
  `intSergeevList_nodup`.
* Polynomial-time explicitness and binary-size bounds: `sergeevBitLen_sub_two_ge_k`,
  `sergeevBitLen_sub_two_le`, `length_encodeBinaryNatList_sergeevList_le`,
  `length_encodeBinaryNatList_sergeevList_le_poly`, `computableInPolyTime_sergeevList`,
  `sergeevList_explicit_construction`.
* Concrete explicitness witnesses at `(n, k) = (2, 2)` and `(3, 2)`.

## Source correspondence

* `main.tex`, Abstract, Introduction, and Construction:
  * Equivalence of the sieve + discrete-log algorithm with $H[n, k]$:
    `sergeevRawBitLen_eq_sergeevBitLen`, `sergeevRawTerm_eq_sergeevTerm`,
    `sergeevRawList_eq_sergeevList`.
  * Explicitness in $(n + k)^{O(1)}$ time and binary code size:
    `computableInPolyTime_sergeevList`, `sergeevBitLen_sub_two_ge_k`,
    `length_encodeBinaryNatList_sergeevList_le`, `sergeevList_explicit_construction`.
-/

public section

namespace Papers.arxiv_2304_03988

open Computability

section BitLengthEquivalence

/-- For any odd integer `m ≥ 3`, the binary bit-length `(Nat.bits m).length` equals
`Nat.clog 2 m`. -/
theorem bits_length_eq_clog_two_of_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    m.bits.length = Nat.clog 2 m := by
  have hlt : m < 2 ^ m.bits.length := by
    simpa [encodeBinaryNat_def] using lt_two_pow_length_encodeBinaryNat m
  have hlen1 : 1 ≤ m.bits.length := by
    by_contra h0
    have hpow : 2 ^ m.bits.length = 1 := by rw [show m.bits.length = 0 by omega, pow_zero]
    omega
  have hle : 2 ^ (m.bits.length - 1) ≤ m := by
    by_contra! hlt_sub
    have hle_sub : m.bits.length ≤ m.bits.length - 1 := by
      simpa [encodeBinaryNat_def] using
        length_encodeBinaryNat_le_of_lt_two_pow m (m.bits.length - 1) hlt_sub
    omega
  have hlen2 : 2 ≤ m.bits.length := by
    by_contra h1
    have hpow : 2 ^ m.bits.length ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hne : m ≠ 2 ^ (m.bits.length - 1) := by
    intro heq
    have heven : Even (2 ^ (m.bits.length - 1)) := even_two.pow_of_ne_zero (by omega)
    rw [← heq] at heven
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  have hpow_lt : 2 ^ (m.bits.length - 1) < m := lt_of_le_of_ne hle hne.symm
  have hclog_gt : m.bits.length - 1 < Nat.clog 2 m :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hpow_lt
  have hclog_le : Nat.clog 2 m ≤ m.bits.length :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hlt.le
  omega

/-- For `1 ≤ n` and `1 ≤ k`, the polynomial-time bit-length `sergeevRawBitLen n k`
agrees identically with `sergeevBitLen n k`. -/
theorem sergeevRawBitLen_eq_sergeevBitLen {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    sergeevRawBitLen n k = sergeevBitLen n k := by
  rw [sergeevRawBitLen_eq n k hn, sergeevBitLen_def]
  have hp3 : 3 ≤ Nat.nth Nat.Prime n := by
    rw [← Nat.nth_prime_one_eq_three]
    exact Nat.nth_monotone Nat.infinite_setOfPred_prime hn
  have hpow3 : 3 ≤ Nat.nth Nat.Prime n ^ k := hp3.trans (Nat.le_self_pow (by omega) _)
  have hpprime : Nat.Prime (Nat.nth Nat.Prime n) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hpodd : Odd (Nat.nth Nat.Prime n) := hpprime.odd_of_ne_two (by omega)
  rw [bits_length_eq_clog_two_of_odd hpow3 hpodd.pow]

/-- At `k = 0`, `sergeevRawBitLen n 0 = 2` for every `n`. -/
@[simp]
theorem sergeevRawBitLen_zero_right (n : ℕ) : sergeevRawBitLen n 0 = 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · change 1 + (normBits (iterUnary
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦
        let W' := 1 + q.1.1.2 * (2 * q.1.1.1 + 4)
        bitsMulMod W' q.2
          (toBits W' (nthOddPrimeSieve q.1.1.1 q.1.1.1)))
      (fun p : ℕ × ℕ ↦ toBits (1 + p.2 * (2 * p.1 + 4)) 1) (0, 0) 0)).length = 2
    rw [iterUnary_zero]
    dsimp only
    rw [show 1 + 0 * (2 * 0 + 4) = 1 by decide, normBits_toBits_eq_bits 1 1 (by decide)]
    decide
  · rw [sergeevRawBitLen_eq n 0 hn, pow_zero]
    decide

/-- At `k = 0`, `sergeevBitLen n 0 = 1` for every `n`. -/
@[simp]
theorem sergeevBitLen_zero_right (n : ℕ) : sergeevBitLen n 0 = 1 := by
  rw [sergeevBitLen_def, pow_zero, Nat.clog_one_right]

/-- At `k = 0`, `sergeevRawTerm n 0 i = 0` for all `n` and `i`. -/
@[simp]
theorem sergeevRawTerm_zero_right (n i : ℕ) : sergeevRawTerm n 0 i = 0 := by
  have hlt := sergeevRawTerm_lt n 0 i
  rw [sergeevRawBitLen_zero_right] at hlt
  omega

/-- At `k = 0`, `sergeevTerm n 0 i = 0` for all `n` and `i`. -/
@[simp]
theorem sergeevTerm_zero_right (n i : ℕ) : sergeevTerm n 0 i = 0 := by
  have hlt := sergeevTerm_lt n 0 i
  rw [sergeevModulus_def, sergeevBitLen_zero_right] at hlt
  omega

/-- For `1 ≤ n`, `1 ≤ k`, and `1 ≤ i ≤ n`, the polynomial-time discrete-log term
`sergeevRawTerm n k i` agrees identically with `sergeevTerm n k i`. -/
theorem sergeevRawTerm_eq_sergeevTerm {n k i : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hi1 : 1 ≤ i)
    (hin : i ≤ n) :
    sergeevRawTerm n k i = sergeevTerm n k i := by
  have hr : sergeevRawBitLen n k = sergeevBitLen n k :=
    sergeevRawBitLen_eq_sergeevBitLen hn hk
  have hlt : sergeevRawTerm n k i < 2 ^ (sergeevBitLen n k - 2) := by
    have h0 := sergeevRawTerm_lt n k i
    rwa [hr] at h0
  have hspec := sergeevRawTerm_spec n k i hn hi1 hin
  dsimp only at hspec
  rw [hr] at hspec
  set r := sergeevBitLen n k
  set p := Nat.nth Nat.Prime i
  set h := sergeevRawTerm n k i
  have hmod : (p : ZMod (2 ^ r)) = (5 : ZMod (2 ^ r)) ^ h ∨
      (p : ZMod (2 ^ r)) = -((5 : ZMod (2 ^ r)) ^ h) := by
    rcases hspec with hpos | hneg
    · left
      have hcast := (ZMod.natCast_eq_natCast_iff p (5 ^ h) (2 ^ r)).mpr hpos
      push_cast at hcast
      exact hcast
    · right
      have hzero : ((p + 5 ^ h : ℕ) : ZMod (2 ^ r)) = 0 :=
        (ZMod.natCast_eq_zero_iff (p + 5 ^ h) (2 ^ r)).mpr (Nat.dvd_of_mod_eq_zero hneg)
      push_cast at hzero
      exact eq_neg_of_add_eq_zero_left hzero
  have hcop : Nat.Coprime p (2 ^ r) := coprime_nth_prime_two_pow_sergeevBitLen hi1
  let u : (ZMod (2 ^ r))ˣ := ZMod.unitOfCoprime p hcop
  have hlog : twoPowUnitLog5 r u = h := by
    rcases hmod with hpos | hneg
    · have hu : u = (ZMod.unitFive (n := r)) ^ h := by
        ext
        simpa [u, ZMod.coe_unitOfCoprime, Units.val_pow_eq_pow_val, ZMod.coe_unitFive]
          using hpos
      rw [hu, twoPowUnitLog5_unitFive_pow hlt]
    · have hu : u = -(ZMod.unitFive (n := r)) ^ h := by
        ext
        simpa [u, ZMod.coe_unitOfCoprime, Units.val_neg, Units.val_pow_eq_pow_val,
          ZMod.coe_unitFive] using hneg
      rw [hu, twoPowUnitLog5_neg_unitFive_pow hlt]
  have hterm : sergeevTerm n k i = twoPowUnitLog5 r u :=
    sergeevTerm_of_one_le hi1 hcop
  rw [hterm, hlog]

end BitLengthEquivalence

section ListAPI

/-- The ordered list `[h_1, ..., h_n]` of terms of Sergeev's $B_k$-sequence `H[n, k]` in `ℕ`. -/
@[expose]
noncomputable def sergeevList (n k : ℕ) : List ℕ :=
  (List.range n).map (fun i ↦ sergeevTerm n k (i + 1))

/-- Definitional unfolding of `sergeevList`. -/
theorem sergeevList_def (n k : ℕ) :
    sergeevList n k = (List.range n).map (fun i ↦ sergeevTerm n k (i + 1)) :=
  rfl

/-- At `n = 0`, `sergeevList 0 k` is empty. -/
@[simp, grind =]
theorem sergeevList_zero (k : ℕ) : sergeevList 0 k = [] :=
  rfl

/-- Length of `sergeevList n k`: always `n`. -/
@[simp, grind =]
theorem length_sergeevList (n k : ℕ) : (sergeevList n k).length = n := by
  simp [sergeevList_def]

/-- Converting `sergeevList n k` to a `Finset ℕ` recovers `sergeevFinset n k`. -/
@[simp, grind =]
theorem sergeevList_toFinset (n k : ℕ) : (sergeevList n k).toFinset = sergeevFinset n k := by
  ext x
  simp only [List.mem_toFinset, sergeevList_def, List.mem_map, List.mem_range,
    mem_sergeevFinset_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i + 1, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨i, ⟨hi1, hin⟩, rfl⟩
    exact ⟨i - 1, by omega, by rw [show i - 1 + 1 = i by omega]⟩

/-- Membership characterization for `sergeevList`. -/
theorem mem_sergeevList_iff {n k x : ℕ} : x ∈ sergeevList n k ↔ x ∈ sergeevFinset n k := by
  rw [← sergeevList_toFinset, List.mem_toFinset]

/-- For `1 ≤ k`, `sergeevList n k` has no duplicate elements. -/
theorem sergeevList_nodup (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : (sergeevList n k).Nodup := by
  have hlen : (sergeevList n k).dedup.length = (sergeevList n k).length := by
    have hcard : (sergeevList n k).toFinset.card = n := by
      rw [sergeevList_toFinset, card_sergeevFinset n hk]
    rw [← List.card_toFinset, hcard, length_sergeevList]
  have hdedup : (sergeevList n k).dedup = sergeevList n k :=
    (List.dedup_sublist (sergeevList n k)).eq_of_length hlen
  rw [← hdedup]
  exact List.nodup_dedup _

private lemma sergeevRawList_eq (n k : ℕ) :
    sergeevRawList n k =
      (List.range n).map (fun i ↦ sergeevRawTerm n k (i + 1)) :=
  rfl

/-- Unconditional equality between the polynomial-time raw sequence list
`sergeevRawList n k` and `sergeevList n k` for all `n, k : ℕ`. -/
theorem sergeevRawList_eq_sergeevList (n k : ℕ) :
    sergeevRawList n k = sergeevList n k := by
  rw [sergeevRawList_eq, sergeevList_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine List.map_congr_left fun i _ ↦ ?_
      rw [sergeevRawTerm_zero_right, sergeevTerm_zero_right]
    · refine List.map_congr_left fun i hi ↦ ?_
      rw [List.mem_range] at hi
      exact sergeevRawTerm_eq_sergeevTerm hn hk (by omega) (by omega)

/-- The ordered list `[h_1, ..., h_n]` of terms of Sergeev's $B_k$-sequence `H[n, k]` in `ℤ`. -/
@[expose]
noncomputable def intSergeevList (n k : ℕ) : List ℤ :=
  (sergeevList n k).map (Nat.cast : ℕ → ℤ)

/-- Definitional unfolding of `intSergeevList`. -/
theorem intSergeevList_def (n k : ℕ) :
    intSergeevList n k = (sergeevList n k).map (Nat.cast : ℕ → ℤ) :=
  rfl

/-- At `n = 0`, `intSergeevList 0 k` is empty. -/
@[simp, grind =]
theorem intSergeevList_zero (k : ℕ) : intSergeevList 0 k = [] :=
  rfl

/-- Length of `intSergeevList n k`: always `n`. -/
@[simp, grind =]
theorem length_intSergeevList (n k : ℕ) : (intSergeevList n k).length = n := by
  simp [intSergeevList_def]

/-- Converting `intSergeevList n k` to a `Finset ℤ` recovers `intSergeevFinset n k`. -/
@[simp, grind =]
theorem intSergeevList_toFinset (n k : ℕ) :
    (intSergeevList n k).toFinset = intSergeevFinset n k := by
  ext x
  simp only [List.mem_toFinset, intSergeevList_def, List.mem_map, mem_sergeevList_iff,
    intSergeevFinset_def, Finset.mem_image]

/-- Membership characterization for `intSergeevList`. -/
theorem mem_intSergeevList_iff {n k : ℕ} {x : ℤ} :
    x ∈ intSergeevList n k ↔ x ∈ intSergeevFinset n k := by
  rw [← intSergeevList_toFinset, List.mem_toFinset]

/-- For `1 ≤ k`, `intSergeevList n k` has no duplicate elements. -/
theorem intSergeevList_nodup (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : (intSergeevList n k).Nodup :=
  (sergeevList_nodup n hk).map Nat.cast_injective

end ListAPI

section ExplicitnessBounds

/-- For `1 ≤ n` and `1 ≤ k`, the fixed bit-width `sergeevBitLen n k - 2` of elements in
`H[n, k]` is at least `k`. -/
theorem sergeevBitLen_sub_two_ge_k {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    k ≤ sergeevBitLen n k - 2 := by
  have hp3 : 3 ≤ Nat.nth Nat.Prime n := by
    rw [← Nat.nth_prime_one_eq_three]
    exact Nat.nth_monotone Nat.infinite_setOfPred_prime hn
  have h2ltp : 2 < Nat.nth Nat.Prime n := by omega
  have hpow_lt : 2 ^ k < Nat.nth Nat.Prime n ^ k := Nat.pow_lt_pow_left h2ltp (by omega)
  have hlt_r1 : 2 ^ k < 2 ^ (sergeevBitLen n k - 1) :=
    hpow_lt.trans (nth_prime_pow_lt_two_pow_sub_one hn hk)
  have hk_lt : k < sergeevBitLen n k - 1 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_r1
  have hr3 : 3 ≤ sergeevBitLen n k := three_le_sergeevBitLen hn hk
  omega

private lemma two_mul_add_two_le_two_pow (n : ℕ) : 2 * n * (n + 2) ≤ 2 ^ (2 * n + 4) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases n with _ | n
    · decide
    · have h1 : 2 * (n + 1 + 1) * (n + 1 + 1 + 2) ≤ 4 * (2 * (n + 1) * (n + 1 + 2)) := by
        nlinarith
      calc 2 * (n + 1 + 1) * (n + 1 + 1 + 2) ≤ 4 * 2 ^ (2 * (n + 1) + 4) := by omega
        _ = 2 ^ (2 * (n + 1 + 1) + 4) := by
          rw [show 2 * (n + 1 + 1) + 4 = (2 * (n + 1) + 4) + 2 by omega, pow_add]
          ring

/-- Upper bound `sergeevBitLen n k - 2 ≤ k * (2 * n + 4)` for all `n, k : ℕ`. -/
theorem sergeevBitLen_sub_two_le (n k : ℕ) :
    sergeevBitLen n k - 2 ≤ k * (2 * n + 4) := by
  rw [sergeevBitLen_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hclog_le : Nat.clog 2 (Nat.nth Nat.Prime 0 ^ k) ≤ k :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
        (Nat.le_of_eq (by rw [Nat.nth_prime_zero_eq_two]))
    omega
  · have hp_le : Nat.nth Nat.Prime n ≤ 2 ^ (2 * n + 4) :=
      (nth_prime_le_two_mul_add_two n hn).trans (two_mul_add_two_le_two_pow n)
    have hpow_le : Nat.nth Nat.Prime n ^ k ≤ 2 ^ (k * (2 * n + 4)) := by
      calc Nat.nth Nat.Prime n ^ k ≤ (2 ^ (2 * n + 4)) ^ k := Nat.pow_le_pow_left hp_le k
        _ = 2 ^ (k * (2 * n + 4)) := by rw [← pow_mul, mul_comm]
    have hclog_le : Nat.clog 2 (Nat.nth Nat.Prime n ^ k) ≤ k * (2 * n + 4) :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hpow_le
    omega

/-- Encoded bit-length of `sergeevList n k` under `encodeBinaryNatList` in terms
of the fixed bit-width `sergeevBitLen n k - 2`. -/
theorem length_encodeBinaryNatList_sergeevList_le (n k : ℕ) :
    (encodeBinaryNatList (sergeevList n k)).length ≤
      2 * n + 2 * n * (sergeevBitLen n k - 2) := by
  rw [length_encodeBinaryNatList, length_sergeevList]
  have hsum : ((sergeevList n k).map fun m ↦ m.bits.length).sum ≤
      n * (sergeevBitLen n k - 2) := by
    have hmem : ∀ m ∈ sergeevList n k, m.bits.length ≤ sergeevBitLen n k - 2 := by
      intro m hm
      rw [mem_sergeevList_iff, mem_sergeevFinset_iff] at hm
      obtain ⟨i, _, rfl⟩ := hm
      have hlt : sergeevTerm n k i < 2 ^ (sergeevBitLen n k - 2) := by
        simpa [sergeevModulus_def] using sergeevTerm_lt n k i
      simpa [encodeBinaryNat_def] using
        length_encodeBinaryNat_le_of_lt_two_pow (sergeevTerm n k i) (sergeevBitLen n k - 2) hlt
    have hle_const : ∀ L : List ℕ, (∀ m ∈ L, m.bits.length ≤ sergeevBitLen n k - 2) →
        (L.map fun m ↦ m.bits.length).sum ≤ L.length * (sergeevBitLen n k - 2) := by
      intro L hL
      induction L with
      | nil => simp
      | cons a as ih =>
        have ha := hL a List.mem_cons_self
        have has := ih fun m hm ↦ hL m (List.mem_cons_of_mem _ hm)
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [Nat.add_one_mul]
        omega
    simpa [length_sergeevList] using hle_const (sergeevList n k) hmem
  rw [Nat.mul_assoc]
  omega

/-- Polynomial encoded bit-length bound
`(encodeBinaryNatList (sergeevList n k)).length ≤ 2 * n + 2 * n * k * (2 * n + 4)`
for all `n, k : ℕ`. -/
theorem length_encodeBinaryNatList_sergeevList_le_poly (n k : ℕ) :
    (encodeBinaryNatList (sergeevList n k)).length ≤
      2 * n + 2 * n * k * (2 * n + 4) := by
  have h1 := length_encodeBinaryNatList_sergeevList_le n k
  have h2 := sergeevBitLen_sub_two_le n k
  have hmul : 2 * n * (sergeevBitLen n k - 2) ≤ 2 * n * (k * (2 * n + 4)) :=
    Nat.mul_le_mul_left (2 * n) h2
  rw [← Nat.mul_assoc] at hmul
  omega

/-- `sergeevList` is computable in polynomial time on `Turing.FinTM2` under unary input
`(n, k)` and prefix-free binary output `encodeBinaryNatList`. -/
theorem computableInPolyTime_sergeevList :
    ComputableInPolyTime
      (encodeProdList unaryUnit unaryUnit)
      encodeBinaryNatList (fun p ↦ sergeevList p.1 p.2) :=
  computableInPolyTime_sergeevRawList.of_eq fun p ↦
    sergeevRawList_eq_sergeevList p.1 p.2

/-- Full polynomial-time explicitness theorem for Sergeev's finite $B_k$-sequence `H[n, k]`:
there exists a finite-alphabet multi-stack Turing machine `M` computing `sergeevList n k` in
binary list encoding within polynomial time `M.time.eval (n + k)` such that for all `1 ≤ n` and
`1 ≤ k`, the output list has length `n` with no duplicates, realizes the $n$-element additive
$B_k[1]$-sets in `ℕ`, `ZMod (sergeevModulus n k)`, and `ℤ`, satisfies the prime-power and
`2 * n * Real.logb 2 (n + 2)` upper bounds, and executes in polynomial time in the binary code
size `n * (sergeevBitLen n k - 2)` with output encoding length bounded by
`2 * n + 2 * n * (sergeevBitLen n k - 2)`. -/
theorem sergeevList_explicit_construction :
    ∃ M : Turing.TM2ComputableInPolyTime
        (encodeProdList unaryUnit unaryUnit)
        encodeBinaryNatList (fun p ↦ sergeevList p.1 p.2),
      ∀ {n k : ℕ}, 1 ≤ n → 1 ≤ k →
        let bitWidth := sergeevBitLen n k - 2
        (sergeevList n k).length = n ∧
          (sergeevList n k).Nodup ∧
          (sergeevList n k).toFinset = sergeevFinset n k ∧
          (sergeevFinset n k).card = n ∧
          Set.IsAddSidonOfOrder (sergeevFinset n k : Set ℕ) k 1 ∧
          Set.IsAddSidonOfOrder
            (sergeevZModFinset n k : Set (ZMod (sergeevModulus n k))) k 1 ∧
          Set.IsAddSidonOfOrder (intSergeevFinset n k : Set ℤ) k 1 ∧
          (∀ h ∈ sergeevList n k, h < 2 ^ bitWidth) ∧
          (∀ h ∈ sergeevList n k, (h : ℝ) < (2 * (n : ℝ) * Real.logb 2 (n + 2)) ^ k) ∧
          (sergeevModulus n k : ℝ) < (Nat.nth Nat.Prime n : ℝ) ^ k ∧
          (Nat.nth Nat.Prime n : ℝ) ^ k < (2 * (n : ℝ) * Real.logb 2 (n + 2)) ^ k ∧
          k ≤ bitWidth ∧
          n + k ≤ 2 * (n * bitWidth) ∧
          (M.outputsFun (n, k)).steps ≤ M.time.eval (n + k) ∧
          M.time.eval (n + k) ≤ M.time.eval (2 * (n * bitWidth)) ∧
          (encodeBinaryNatList (sergeevList n k)).length ≤
            2 * n + 2 * n * bitWidth := by
  obtain ⟨M⟩ := computableInPolyTime_iff.mp computableInPolyTime_sergeevList
  refine ⟨M, fun {n k} hn hk ↦ ?_⟩
  intro bitWidth
  have hk_le : k ≤ bitWidth := sergeevBitLen_sub_two_ge_k hn hk
  have hbw1 : 1 ≤ bitWidth := hk.trans hk_le
  have hn_le : n ≤ n * bitWidth := Nat.le_mul_of_pos_right n hbw1
  have hk_mul : k ≤ n * bitWidth := hk_le.trans (Nat.le_mul_of_pos_left bitWidth hn)
  have hnk_le : n + k ≤ 2 * (n * bitWidth) := by omega
  have hlen_in :
      (encodeProdList unaryUnit unaryUnit (n, k)).length = n + k := by
    simp
  have hsteps : (M.outputsFun (n, k)).steps ≤ M.time.eval (n + k) := by
    simpa [hlen_in] using (M.outputsFun (n, k)).steps_le_m
  have htime_mono : M.time.eval (n + k) ≤ M.time.eval (2 * (n * bitWidth)) :=
    M.time.monotone_eval_nat hnk_le
  have hlt_bw : ∀ h ∈ sergeevList n k, h < 2 ^ bitWidth := by
    intro h hh
    rw [mem_sergeevList_iff, mem_sergeevFinset_iff] at hh
    obtain ⟨i, _, rfl⟩ := hh
    simpa [bitWidth, sergeevModulus_def] using sergeevTerm_lt n k i
  have hmod := sergeevModulus_lt_pow_lt hn hk
  refine ⟨length_sergeevList n k, sergeevList_nodup n hk, sergeevList_toFinset n k,
    card_sergeevFinset n hk, isAddSidonOfOrder_sergeevFinset n k,
    isAddSidonOfOrder_sergeevZModFinset n k, isAddSidonOfOrder_intSergeevFinset n k,
    hlt_bw, fun h hh ↦ sergeevFinset_lt_bound (mem_sergeevList_iff.mp hh),
    hmod.1, hmod.2, hk_le, hnk_le, hsteps, htime_mono,
    length_encodeBinaryNatList_sergeevList_le n k⟩

end ExplicitnessBounds

section ConcreteWitnesses

/-- Concrete list evaluation at `(n, k) = (2, 2)`: `sergeevList 2 2 = [3, 1]`. -/
theorem sergeevList_two_two : sergeevList 2 2 = [3, 1] := by
  rw [sergeevList_def, show List.range 2 = [0, 1] by decide, List.map_cons, List.map_cons,
    List.map_nil, zero_add, show 1 + 1 = 2 by rfl,
    sergeevTerm_two_two_one, sergeevTerm_two_two_two]

/-- Concrete raw polynomial-time list evaluation at `(2, 2)`:
`sergeevRawList 2 2 = [3, 1]`. -/
theorem sergeevRawList_two_two : sergeevRawList 2 2 = [3, 1] := by
  rw [sergeevRawList_eq_sergeevList, sergeevList_two_two]

/-- Concrete prefix-free binary encoding length at `(2, 2)`:
`(encodeBinaryNatList (sergeevList 2 2)).length = 10`. -/
theorem length_encodeBinaryNatList_sergeevList_two_two :
    (encodeBinaryNatList (sergeevList 2 2)).length = 10 := by
  rw [sergeevList_two_two, length_encodeBinaryNatList]
  decide

/-- Concrete list evaluation at `(n, k) = (3, 2)`: `sergeevList 3 2 = [3, 1, 10]`. -/
theorem sergeevList_three_two : sergeevList 3 2 = [3, 1, 10] := by
  rw [sergeevList_def, show List.range 3 = [0, 1, 2] by decide, List.map_cons, List.map_cons,
    List.map_cons, List.map_nil, zero_add, show 1 + 1 = 2 by rfl, show 2 + 1 = 3 by rfl,
    sergeevTerm_three_two_one, sergeevTerm_three_two_two, sergeevTerm_three_two_three]

/-- Concrete raw polynomial-time list evaluation at `(3, 2)`:
`sergeevRawList 3 2 = [3, 1, 10]`. -/
theorem sergeevRawList_three_two : sergeevRawList 3 2 = [3, 1, 10] := by
  rw [sergeevRawList_eq_sergeevList, sergeevList_three_two]

/-- Concrete prefix-free binary encoding length at `(3, 2)`:
`(encodeBinaryNatList (sergeevList 3 2)).length = 20`. -/
theorem length_encodeBinaryNatList_sergeevList_three_two :
    (encodeBinaryNatList (sergeevList 3 2)).length = 20 := by
  rw [sergeevList_three_two, length_encodeBinaryNatList]
  decide

/-- Concrete non-vacuity explicitness witness at `(n, k) = (2, 2)` and `(3, 2)` verifying
exact list values, agreement with `sergeevRawList`, `Nodup`, `Finset` realization,
and encoded binary bit-lengths. -/
theorem sergeev_concrete_explicitness_witness :
    sergeevList 2 2 = [3, 1] ∧
      sergeevRawList 2 2 = sergeevList 2 2 ∧
      (sergeevList 2 2).Nodup ∧
      (sergeevList 2 2).toFinset = sergeevFinset 2 2 ∧
      (encodeBinaryNatList (sergeevList 2 2)).length = 10 ∧
      sergeevList 3 2 = [3, 1, 10] ∧
      sergeevRawList 3 2 = sergeevList 3 2 ∧
      (sergeevList 3 2).Nodup ∧
      (sergeevList 3 2).toFinset = sergeevFinset 3 2 ∧
      (encodeBinaryNatList (sergeevList 3 2)).length = 20 :=
  ⟨sergeevList_two_two, sergeevRawList_eq_sergeevList 2 2, sergeevList_nodup 2 (by decide),
    sergeevList_toFinset 2 2, length_encodeBinaryNatList_sergeevList_two_two,
    sergeevList_three_two, sergeevRawList_eq_sergeevList 3 2, sergeevList_nodup 3 (by decide),
    sergeevList_toFinset 3 2, length_encodeBinaryNatList_sergeevList_three_two⟩

/-- Concrete integer list evaluation at `(n, k) = (2, 2)`: `intSergeevList 2 2 = [3, 1]`. -/
theorem intSergeevList_two_two : intSergeevList 2 2 = [3, 1] := by
  rw [intSergeevList_def, sergeevList_two_two]
  decide

/-- Concrete integer list evaluation at `(n, k) = (3, 2)`:
`intSergeevList 3 2 = [3, 1, 10]`. -/
theorem intSergeevList_three_two : intSergeevList 3 2 = [3, 1, 10] := by
  rw [intSergeevList_def, sergeevList_three_two]
  decide

end ConcreteWitnesses

end Papers.arxiv_2304_03988
