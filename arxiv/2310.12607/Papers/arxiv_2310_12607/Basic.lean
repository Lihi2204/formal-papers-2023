module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Frank, "Moment Generating Stirling
   Numbers of the first kind and Applications", arXiv:2310.12607,
   https://arxiv.org/abs/2310.12607. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Moment Generating Stirling Numbers: Definitions and Basic Evaluations

Foundational definitions and boundary identities for moment generating Stirling numbers of the first
kind (`msn1Nat`, `msn1`) and second kind (`msn2Nat`) over commutative rings, together with the
integer-indexed signed Stirling numbers (`signedStirlingFirstZ`).

## Main declarations

- `Papers.arxiv_2310_12607.msn1Nat`: moment generating Stirling numbers of the first kind
  $c_{i, j, k} = \sum_{r=j}^{i} \binom{r}{j} (-k)^{r - j} s_{i, r}$ over a commutative ring `R`,
  with `k = 0`, above-diagonal vanishing, diagonal `1`, and subdiagonal closed forms.
- `Papers.arxiv_2310_12607.signedStirlingFirstZ`, `Papers.arxiv_2310_12607.msn1`:
  integer-indexed extensions vanishing whenever $i < 0$ or $j < 0$.
- `Papers.arxiv_2310_12607.msn2Nat`: moment generating Stirling numbers of the second kind
  $b_{i, j, k} = \sum_{r=0}^{j} \binom{j}{r} (-1)^{j - r} (r + k)^i$ over `R`, with boundary,
  above-diagonal vanishing, diagonal `i!`, and `k = 0` Stirling evaluations.
- `Papers.arxiv_2310_12607.exists_msn1_msn2_witness`: non-vacuity witness over `ℝ`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.12607`, Section 2.1 and
Equation `\label{a1}`):

- `\label{def}` and negative-index convention (lines 70–74): `msn1Nat`, `msn1Nat_def`,
  `map_msn1Nat`, `msn1Nat_zero_left`, `signedStirlingFirstZ`, `signedStirlingFirstZ_def`,
  `signedStirlingFirstZ_natCast`, `signedStirlingFirstZ_of_lt_zero_left`,
  `signedStirlingFirstZ_of_lt_zero_right`, `signedStirlingFirstZ_of_nonneg`,
  `signedStirlingFirstZ_eq_zero_of_lt`, `msn1`, `msn1_def`, `msn1_natCast`,
  `msn1_of_lt_zero_left`, `msn1_of_lt_zero_right`, `msn1_of_nonneg`, `map_msn1`,
  `msn1_zero_param`, `msn1_eq_zero_of_lt`.
- Lemma 2.1 (`\label{lemma1}`, `\label{a2}`–`\label{a4}`, lines 77–85):
  `msn1Nat_zero_param`, `msn1Nat_eq_zero_of_lt`, `msn1Nat_self`,
  `msn1Nat_succ_self_left_eq_signedStirlingFirst`, `msn1Nat_succ_self_left`.
- Equation `\label{a1}` (line 338): `msn2Nat`, `msn2Nat_def`, `map_msn2Nat`,
  `msn2Nat_zero_right`, `msn2Nat_zero_left`, `msn2Nat_zero_param`, `msn2Nat_eq_zero_of_lt`,
  `msn2Nat_self`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_12607

open Finset

/-! ### Moment generating Stirling numbers of the first kind (`ℕ`-indexed) -/

section Msn1Nat

private lemma signedStirlingFirst_succ_self_left (i : ℕ) :
    Nat.signedStirlingFirst (i + 1) i = -((i + 1).choose 2 : ℤ) := by
  induction i with
  | zero => simp
  | succ m ih =>
    rw [Nat.signedStirlingFirst_succ_succ (m + 1) m, ih, Nat.signedStirlingFirst_self,
      show m + 1 + 1 = (m + 1) + 1 from rfl, Nat.choose_succ_succ (m + 1) 1,
      Nat.choose_one_right]
    push_cast
    ring

/-- The moment generating Stirling number of the first kind
$c_{i, j, k} = \sum_{r=j}^{i} \binom{r}{j} (-k)^{r - j} s_{i, r}$ over a commutative ring `R`,
indexed by `i j : ℕ` and shift parameter `k : R`. -/
def msn1Nat {R : Type*} [CommRing R] (i j : ℕ) (k : R) : R :=
  ∑ r ∈ Finset.Icc j i, (r.choose j : R) * (-k) ^ (r - j) * (Nat.signedStirlingFirst i r : R)

/-- Unfolding identity for `Papers.arxiv_2310_12607.msn1Nat`. -/
theorem msn1Nat_def {R : Type*} [CommRing R] (i j : ℕ) (k : R) :
    msn1Nat i j k =
      ∑ r ∈ Finset.Icc j i,
        (r.choose j : R) * (-k) ^ (r - j) * (Nat.signedStirlingFirst i r : R) := by
  rfl

/-- Ring homomorphisms preserve `Papers.arxiv_2310_12607.msn1Nat`. -/
@[simp, grind =]
theorem map_msn1Nat {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i j : ℕ) (k : R) :
    f (msn1Nat i j k) = msn1Nat i j (f k) := by
  simp [msn1Nat_def]

/-- Above-diagonal vanishing $c_{i, j, k} = 0$ when `i < j`. -/
theorem msn1Nat_eq_zero_of_lt {R : Type*} [CommRing R] {i j : ℕ} {k : R} (h : i < j) :
    msn1Nat i j k = 0 := by
  rw [msn1Nat_def, Finset.Icc_eq_empty (not_le.mpr h), Finset.sum_empty]

/-- Row-zero evaluation $c_{0, j, k} = \delta_{j, 0}$. -/
@[simp, grind =]
theorem msn1Nat_zero_left {R : Type*} [CommRing R] (j : ℕ) (k : R) :
    msn1Nat 0 j k = if j = 0 then 1 else 0 := by
  cases j with
  | zero => simp [msn1Nat_def]
  | succ j => simp [msn1Nat_eq_zero_of_lt (Nat.succ_pos j)]

/-- Main-diagonal evaluation $c_{i, i, k} = 1$. -/
@[simp, grind =]
theorem msn1Nat_self {R : Type*} [CommRing R] (i : ℕ) (k : R) :
    msn1Nat i i k = 1 := by
  simp [msn1Nat_def]

/-- Specialization at `k = 0`: $c_{i, j, 0} = s_{i, j}$. -/
@[simp, grind =]
theorem msn1Nat_zero_param {R : Type*} [CommRing R] (i j : ℕ) :
    msn1Nat i j (0 : R) = (Nat.signedStirlingFirst i j : R) := by
  rcases lt_or_ge i j with hlt | hle
  · rw [msn1Nat_eq_zero_of_lt hlt, Nat.signedStirlingFirst_eq_zero_of_lt hlt, Int.cast_zero]
  · rw [msn1Nat_def, Finset.sum_eq_single j]
    · simp
    · intro r hr hrne
      have hjr : j ≤ r := (Finset.mem_Icc.mp hr).1
      rw [neg_zero, zero_pow (by omega : r - j ≠ 0), mul_zero, zero_mul]
    · intro hj
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩) hj

/-- Subdiagonal evaluation $c_{i + 1, i, k} = s_{i + 1, i} - k (i + 1)$ in terms of signed
Stirling numbers of the first kind. -/
theorem msn1Nat_succ_self_left_eq_signedStirlingFirst {R : Type*} [CommRing R] (i : ℕ) (k : R) :
    msn1Nat (i + 1) i k = (Nat.signedStirlingFirst (i + 1) i : R) - k * (i + 1) := by
  have hpair : Finset.Icc i (i + 1) = {i, i + 1} := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [msn1Nat_def, hpair, Finset.sum_pair (by omega : i ≠ i + 1)]
  simp only [Nat.choose_self, Nat.cast_one, tsub_self, pow_zero, one_mul,
    Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one, Nat.signedStirlingFirst_self,
    Int.cast_one, mul_one, Nat.cast_add]
  ring

/-- Closed subdiagonal evaluation $c_{i + 1, i, k} = -\binom{i + 1}{2} - k (i + 1)$. -/
theorem msn1Nat_succ_self_left {R : Type*} [CommRing R] (i : ℕ) (k : R) :
    msn1Nat (i + 1) i k = -((i + 1).choose 2 : R) - k * (i + 1) := by
  rw [msn1Nat_succ_self_left_eq_signedStirlingFirst, signedStirlingFirst_succ_self_left,
    Int.cast_neg, Int.cast_natCast]

end Msn1Nat

/-! ### Integer-indexed extensions `signedStirlingFirstZ` and `msn1` -/

section IntIndexed

/-- Integer-indexed signed Stirling number of the first kind $s_{i, j} \in \mathbb{Z}$, extending
`Nat.signedStirlingFirst` by `0` whenever `i < 0` or `j < 0`. -/
def signedStirlingFirstZ (i j : ℤ) : ℤ :=
  if 0 ≤ i ∧ 0 ≤ j then Nat.signedStirlingFirst i.toNat j.toNat else 0

/-- Unfolding identity for `Papers.arxiv_2310_12607.signedStirlingFirstZ`. -/
theorem signedStirlingFirstZ_def (i j : ℤ) :
    signedStirlingFirstZ i j =
      if 0 ≤ i ∧ 0 ≤ j then Nat.signedStirlingFirst i.toNat j.toNat else 0 := by
  rfl

/-- Compatibility of `signedStirlingFirstZ` with natural-number indices. -/
@[simp, grind =]
theorem signedStirlingFirstZ_natCast (i j : ℕ) :
    signedStirlingFirstZ (i : ℤ) (j : ℤ) = Nat.signedStirlingFirst i j := by
  simp [signedStirlingFirstZ_def]

/-- Vanishing of `signedStirlingFirstZ` when `i < 0`. -/
@[simp, grind =]
theorem signedStirlingFirstZ_of_lt_zero_left {i : ℤ} (hi : i < 0) (j : ℤ) :
    signedStirlingFirstZ i j = 0 := by
  simp [signedStirlingFirstZ_def, not_le.mpr hi]

/-- Vanishing of `signedStirlingFirstZ` when `j < 0`. -/
@[simp, grind =]
theorem signedStirlingFirstZ_of_lt_zero_right (i : ℤ) {j : ℤ} (hj : j < 0) :
    signedStirlingFirstZ i j = 0 := by
  simp [signedStirlingFirstZ_def, not_le.mpr hj]

/-- Evaluation of `signedStirlingFirstZ` on nonnegative integer indices. -/
theorem signedStirlingFirstZ_of_nonneg {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    signedStirlingFirstZ i j = Nat.signedStirlingFirst i.toNat j.toNat := by
  simp [signedStirlingFirstZ_def, hi, hj]

/-- Above-diagonal vanishing $s_{i, j} = 0$ for all `i < j` in `ℤ`. -/
theorem signedStirlingFirstZ_eq_zero_of_lt {i j : ℤ} (h : i < j) :
    signedStirlingFirstZ i j = 0 := by
  rcases lt_or_ge i 0 with hi | hi
  · exact signedStirlingFirstZ_of_lt_zero_left hi j
  · have hj : 0 ≤ j := le_trans hi h.le
    rw [signedStirlingFirstZ_of_nonneg hi hj]
    exact Nat.signedStirlingFirst_eq_zero_of_lt (by omega)

/-- Integer-indexed moment generating Stirling number of the first kind $c_{i, j, k} \in R$,
extending `msn1Nat` by `0` whenever `i < 0` or `j < 0`. -/
def msn1 {R : Type*} [CommRing R] (i j : ℤ) (k : R) : R :=
  if 0 ≤ i ∧ 0 ≤ j then msn1Nat i.toNat j.toNat k else 0

/-- Unfolding identity for `Papers.arxiv_2310_12607.msn1`. -/
theorem msn1_def {R : Type*} [CommRing R] (i j : ℤ) (k : R) :
    msn1 i j k = if 0 ≤ i ∧ 0 ≤ j then msn1Nat i.toNat j.toNat k else 0 := by
  rfl

/-- Compatibility of `msn1` with natural-number indices. -/
@[simp, grind =]
theorem msn1_natCast {R : Type*} [CommRing R] (i j : ℕ) (k : R) :
    msn1 (i : ℤ) (j : ℤ) k = msn1Nat i j k := by
  simp [msn1_def]

/-- Vanishing $c_{i, j, k} = 0$ when `i < 0`. -/
@[simp, grind =]
theorem msn1_of_lt_zero_left {R : Type*} [CommRing R] {i : ℤ} (hi : i < 0) (j : ℤ) (k : R) :
    msn1 i j k = 0 := by
  simp [msn1_def, not_le.mpr hi]

/-- Vanishing $c_{i, j, k} = 0$ when `j < 0`. -/
@[simp, grind =]
theorem msn1_of_lt_zero_right {R : Type*} [CommRing R] (i : ℤ) {j : ℤ} (hj : j < 0) (k : R) :
    msn1 i j k = 0 := by
  simp [msn1_def, not_le.mpr hj]

/-- Evaluation of `msn1` on nonnegative integer indices. -/
theorem msn1_of_nonneg {R : Type*} [CommRing R] {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (k : R) :
    msn1 i j k = msn1Nat i.toNat j.toNat k := by
  simp [msn1_def, hi, hj]

/-- Ring homomorphisms preserve `Papers.arxiv_2310_12607.msn1`. -/
@[simp, grind =]
theorem map_msn1 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i j : ℤ) (k : R) :
    f (msn1 i j k) = msn1 i j (f k) := by
  by_cases h : 0 ≤ i ∧ 0 ≤ j <;> simp [msn1_def, h]

/-- Specialization of `msn1` at `k = 0`. -/
@[simp, grind =]
theorem msn1_zero_param {R : Type*} [CommRing R] (i j : ℤ) :
    msn1 i j (0 : R) = (signedStirlingFirstZ i j : R) := by
  by_cases h : 0 ≤ i ∧ 0 ≤ j <;> simp [msn1_def, signedStirlingFirstZ_def, h]

/-- Above-diagonal vanishing $c_{i, j, k} = 0$ for all `i < j` in `ℤ`. -/
theorem msn1_eq_zero_of_lt {R : Type*} [CommRing R] {i j : ℤ} {k : R} (h : i < j) :
    msn1 i j k = 0 := by
  rcases lt_or_ge i 0 with hi | hi
  · exact msn1_of_lt_zero_left hi j k
  · have hj : 0 ≤ j := le_trans hi h.le
    rw [msn1_of_nonneg hi hj]
    exact msn1Nat_eq_zero_of_lt (by omega)

end IntIndexed

/-! ### Moment generating Stirling numbers of the second kind (`msn2Nat`) -/

section Msn2Nat

/-- The moment generating Stirling number of the second kind
$b_{i, j, k} = \sum_{r=0}^{j} \binom{j}{r} (-1)^{j - r} (r + k)^i$ over a commutative ring `R`,
indexed by `i j : ℕ` and shift parameter `k : R`. -/
def msn2Nat {R : Type*} [CommRing R] (i j : ℕ) (k : R) : R :=
  ∑ r ∈ Finset.range (j + 1), (j.choose r : R) * (-1 : R) ^ (j - r) * ((r : R) + k) ^ i

/-- Unfolding identity for `Papers.arxiv_2310_12607.msn2Nat`. -/
theorem msn2Nat_def {R : Type*} [CommRing R] (i j : ℕ) (k : R) :
    msn2Nat i j k =
      ∑ r ∈ Finset.range (j + 1), (j.choose r : R) * (-1 : R) ^ (j - r) * ((r : R) + k) ^ i := by
  rfl

/-- Ring homomorphisms preserve `Papers.arxiv_2310_12607.msn2Nat`. -/
@[simp, grind =]
theorem map_msn2Nat {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i j : ℕ) (k : R) :
    f (msn2Nat i j k) = msn2Nat i j (f k) := by
  simp [msn2Nat_def]

/-- Column-zero evaluation $b_{i, 0, k} = k^i$. -/
@[simp, grind =]
theorem msn2Nat_zero_right {R : Type*} [CommRing R] (i : ℕ) (k : R) :
    msn2Nat i 0 k = k ^ i := by
  simp [msn2Nat_def]

/-- Row-zero evaluation $b_{0, j, k} = \delta_{j, 0}$. -/
@[simp, grind =]
theorem msn2Nat_zero_left {R : Type*} [CommRing R] (j : ℕ) (k : R) :
    msn2Nat 0 j k = if j = 0 then 1 else 0 := by
  have hsum :
      msn2Nat 0 j k =
        ∑ r ∈ Finset.range (j + 1), (1 : R) ^ r * (-1 : R) ^ (j - r) * (j.choose r : R) := by
    rw [msn2Nat_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hsum, ← add_pow (1 : R) (-1 : R) j, add_neg_cancel]
  cases j <;> simp

/-- Specialization at `k = 0`: $b_{i, j, 0} = j!\, S(i, j)$. -/
@[simp, grind =]
theorem msn2Nat_zero_param {R : Type*} [CommRing R] (i j : ℕ) :
    msn2Nat i j (0 : R) = (j.factorial * Nat.stirlingSecond i j : R) := by
  have hint : msn2Nat i j (0 : ℤ) = ((j.factorial * Nat.stirlingSecond i j : ℕ) : ℤ) := by
    rw [Nat.factorial_mul_stirlingSecond_eq_alternating_sum i j, msn2Nat_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hmap := map_msn2Nat (Int.castRingHom R) i j 0
  rw [map_zero] at hmap
  rw [← hmap, hint]
  simp

private lemma msn2Nat_eq_sum_choose_mul_zero_param {R : Type*} [CommRing R] (i j : ℕ) (k : R) :
    msn2Nat i j k =
      ∑ s ∈ Finset.range (i + 1), (i.choose s : R) * k ^ (i - s) * msn2Nat s j (0 : R) := by
  calc
    msn2Nat i j k
        = ∑ r ∈ Finset.range (j + 1),
            (j.choose r : R) * (-1 : R) ^ (j - r) *
              ∑ s ∈ Finset.range (i + 1), (r : R) ^ s * k ^ (i - s) * (i.choose s : R) := by
          rw [msn2Nat_def]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [add_pow]
    _ = ∑ s ∈ Finset.range (i + 1),
          (i.choose s : R) * k ^ (i - s) *
            ∑ r ∈ Finset.range (j + 1),
              (j.choose r : R) * (-1 : R) ^ (j - r) * ((r : R) + 0) ^ s := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          ring
    _ = ∑ s ∈ Finset.range (i + 1), (i.choose s : R) * k ^ (i - s) * msn2Nat s j (0 : R) := by
          simp_rw [← msn2Nat_def]

/-- Above-diagonal vanishing $b_{i, j, k} = 0$ when `i < j`. -/
theorem msn2Nat_eq_zero_of_lt {R : Type*} [CommRing R] {i j : ℕ} {k : R} (h : i < j) :
    msn2Nat i j k = 0 := by
  rw [msn2Nat_eq_sum_choose_mul_zero_param]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hsj : s < j := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) h
  simp [msn2Nat_zero_param, Nat.stirlingSecond_eq_zero_of_lt hsj]

/-- Main-diagonal evaluation $b_{i, i, k} = i!$. -/
@[simp, grind =]
theorem msn2Nat_self {R : Type*} [CommRing R] (i : ℕ) (k : R) :
    msn2Nat i i k = (i.factorial : R) := by
  rw [msn2Nat_eq_sum_choose_mul_zero_param, Finset.sum_eq_single i]
  · simp [msn2Nat_zero_param, Nat.stirlingSecond_self]
  · intro s hs hsne
    have hsi : s < i := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hsne
    simp [msn2Nat_zero_param, Nat.stirlingSecond_eq_zero_of_lt hsi]
  · intro hi
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hi

end Msn2Nat

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness over `ℝ`: verifies concrete off-diagonal evaluations of `msn1Nat` and
`msn2Nat` for integer and non-integer shift parameters alongside negative-index vanishing. -/
theorem exists_msn1_msn2_witness :
    msn1Nat 2 1 (3 : ℝ) = -7 ∧
      msn2Nat 2 1 (3 : ℝ) = 7 ∧
      msn1Nat 2 1 (1 / 2 : ℝ) = -2 ∧
      msn1 (-1) 1 (3 : ℝ) = 0 ∧
      msn1 1 (-2) (3 : ℝ) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := msn1Nat_succ_self_left 1 (3 : ℝ)
    norm_num at h
    exact h
  · simp only [msn2Nat_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  · have h := msn1Nat_succ_self_left 1 (1 / 2 : ℝ)
    norm_num at h
    exact h
  · simp
  · simp

end Papers.arxiv_2310_12607
