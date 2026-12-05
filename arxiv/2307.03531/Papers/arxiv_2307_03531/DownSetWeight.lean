module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "A Note On The Cross-Sperner
   Families", arXiv:2307.03531, https://arxiv.org/abs/2307.03531. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Down-Sets and Colexicographic Prefix Sums

This module develops the binary Hamming weight function `bitCount`, the colexicographic prefix
weight sum $\sum_{k < M} r^{\mathrm{bitCount}(k)}$, the core subadditivity and compression
inequalities for `colexSum`, and the sharp weighted bound for down-sets in $2^U$:
$$\sum_{E \in \mathcal{D}} r^{|E|} \le \mathrm{colexSum}(r, |\mathcal{D}|)$$
for all rational weights $r \ge 1$. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_03531.bitCount`: binary Hamming weight of a natural number.
* `Papers.arxiv_2307_03531.colexSum`: weighted sum $\sum_{k < M} r^{\mathrm{bitCount}(k)}$.
* `Papers.arxiv_2307_03531.colexSum_add_le`: subadditivity
  $\mathrm{colexSum}(r, a) + \mathrm{colexSum}(r, b) \le \mathrm{colexSum}(r, a + b)$ for $r \ge 1$.
* `Papers.arxiv_2307_03531.colexSum_shift_top`: right-shift domination inside $2^m$.
* `Papers.arxiv_2307_03531.colexSum_down_step`: compression step
  $\mathrm{colexSum}(r, m_0) + r \cdot \mathrm{colexSum}(r, m_1) \le
  \mathrm{colexSum}(r, m_0 + m_1)$ for $m_1 \le m_0$ and $r \ge 1$.
* `Papers.arxiv_2307_03531.colexSum_le_ratio_pow`: linear upper bound
  $\mathrm{colexSum}(r, u) \le \frac{u}{2^m} (1 + r)^m$ for $u \le 2^m$ and $r \ge 1$.
* `Papers.arxiv_2307_03531.IsDownSet`: downward-closed subfamilies of $2^U$.
* `Papers.arxiv_2307_03531.sum_pow_le_colexSum_of_isDownSet`: upper bound on
  $\sum_{E \in \mathcal{D}} r^{|E|}$ in terms of `colexSum r #𝒟` for any down-set $\mathcal{D}$
  and $r \ge 1$.
-/

public section

open Finset

namespace Papers.arxiv_2307_03531

section BitCount

/-- The binary Hamming weight (number of `1`-bits in binary representation) of `n`. -/
def bitCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + bitCount ((n + 1) / 2)

@[simp]
theorem bitCount_zero : bitCount 0 = 0 := by
  rw [bitCount]

theorem bitCount_succ (n : ℕ) :
    bitCount (n + 1) = (n + 1) % 2 + bitCount ((n + 1) / 2) := by
  rw [bitCount]

theorem bitCount_rec (n : ℕ) : bitCount n = n % 2 + bitCount (n / 2) := by
  cases n with
  | zero => simp
  | succ k => exact bitCount_succ k

@[simp]
theorem bitCount_two_mul (n : ℕ) : bitCount (2 * n) = bitCount n := by
  rw [bitCount_rec (2 * n), Nat.mul_mod_right, Nat.mul_div_right _ (by omega), zero_add]

@[simp]
theorem bitCount_two_mul_add_one (n : ℕ) : bitCount (2 * n + 1) = bitCount n + 1 := by
  rw [bitCount_rec (2 * n + 1)]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hmod, hdiv, add_comm]

@[simp]
theorem bitCount_one : bitCount 1 = 1 := by
  simpa using bitCount_two_mul_add_one 0

theorem bitCount_mul_pow_two_add (q : ℕ) {m t : ℕ} (ht : t < 2 ^ m) :
    bitCount (q * 2 ^ m + t) = bitCount q + bitCount t := by
  induction m generalizing t with
  | zero =>
    have ht0 : t = 0 := by simpa using ht
    subst ht0
    simp
  | succ m ih =>
    have hdiv : t / 2 < 2 ^ m := by
      rw [pow_succ'] at ht
      omega
    have hsplit : q * 2 ^ (m + 1) + t = 2 * (q * 2 ^ m + t / 2) + t % 2 := by
      calc q * 2 ^ (m + 1) + t
        _ = q * (2 * 2 ^ m) + (2 * (t / 2) + t % 2) := by
          conv_lhs => rw [pow_succ', ← Nat.div_add_mod t 2]
        _ = 2 * (q * 2 ^ m + t / 2) + t % 2 := by ring
    have ht_split : t = 2 * (t / 2) + t % 2 := (Nat.div_add_mod t 2).symm
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · rw [hsplit, h0, add_zero, bitCount_two_mul, ih hdiv]
      conv_rhs => rw [ht_split, h0, add_zero, bitCount_two_mul]
    · rw [hsplit, h1, bitCount_two_mul_add_one, ih hdiv]
      conv_rhs => rw [ht_split, h1, bitCount_two_mul_add_one]
      omega

theorem bitCount_add_pow_two {k m : ℕ} (hk : k < 2 ^ m) :
    bitCount (k + 2 ^ m) = bitCount k + 1 := by
  rw [add_comm, ← one_mul (2 ^ m), bitCount_mul_pow_two_add 1 hk, bitCount_one, add_comm]

end BitCount

section ColexSum

/-- The colexicographic prefix weight sum $\sum_{k=0}^{M-1} r^{\mathrm{bitCount}(k)}$. -/
def colexSum (r : ℚ) (M : ℕ) : ℚ :=
  ∑ k ∈ range M, r ^ bitCount k

theorem colexSum_def (r : ℚ) (M : ℕ) :
    colexSum r M = ∑ k ∈ range M, r ^ bitCount k := by
  rw [colexSum]

@[simp]
theorem colexSum_zero (r : ℚ) : colexSum r 0 = 0 := by
  simp [colexSum]

@[simp]
theorem colexSum_succ (r : ℚ) (M : ℕ) :
    colexSum r (M + 1) = colexSum r M + r ^ bitCount M := by
  simp [colexSum, Finset.sum_range_succ]

theorem colexSum_one (r : ℚ) : colexSum r 1 = 1 := by
  simp

theorem colexSum_nonneg {r : ℚ} (hr : 0 ≤ r) (M : ℕ) : 0 ≤ colexSum r M := by
  exact Finset.sum_nonneg fun k _ ↦ pow_nonneg hr _

theorem colexSum_mono {r : ℚ} (hr : 0 ≤ r) : Monotone (colexSum r) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun k _ _ ↦ pow_nonneg hr _

private theorem colexSum_mul_pow_two_add_aux (r : ℚ) (q : ℕ) {m t : ℕ} (ht : t ≤ 2 ^ m) :
    colexSum r (q * 2 ^ m + t) = colexSum r (q * 2 ^ m) + r ^ bitCount q * colexSum r t := by
  simp only [colexSum, Finset.sum_range_add]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k < 2 ^ m := (Finset.mem_range.mp hk).trans_le ht
  rw [bitCount_mul_pow_two_add q hkm, pow_add]

theorem colexSum_pow_two (r : ℚ) (m : ℕ) :
    colexSum r (2 ^ m) = (1 + r) ^ m := by
  induction m with
  | zero => simp [colexSum_one]
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 1 * 2 ^ m + 2 ^ m := by
      rw [pow_succ', two_mul, one_mul]
    rw [hpow, colexSum_mul_pow_two_add_aux r 1 (le_refl _), one_mul, bitCount_one, pow_one, ih]
    rw [pow_succ]
    ring

theorem colexSum_pow_two_add (r : ℚ) {m t : ℕ} (ht : t ≤ 2 ^ m) :
    colexSum r (2 ^ m + t) = (1 + r) ^ m + r * colexSum r t := by
  have h := colexSum_mul_pow_two_add_aux r 1 ht
  simpa [colexSum_pow_two] using h

private theorem colexSum_mul_pow_two (r : ℚ) (q m : ℕ) :
    colexSum r (q * 2 ^ m) = colexSum r q * (1 + r) ^ m := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, colexSum_mul_pow_two_add_aux r q (le_refl _), ih, colexSum_pow_two,
      colexSum_succ]
    ring

theorem colexSum_mul_pow_two_add (r : ℚ) (q : ℕ) {m t : ℕ} (ht : t ≤ 2 ^ m) :
    colexSum r (q * 2 ^ m + t) = colexSum r q * (1 + r) ^ m + r ^ bitCount q * colexSum r t := by
  rw [colexSum_mul_pow_two_add_aux r q ht, colexSum_mul_pow_two]

end ColexSum

section ColexSumInequalities

private theorem colexSum_joint_bounds {r : ℚ} (hr : 1 ≤ r) (m : ℕ) :
    (∀ a b : ℕ, a + b ≤ 2 ^ m → colexSum r a + colexSum r b ≤ colexSum r (a + b)) ∧
    (∀ b s : ℕ, s ≤ b → b ≤ 2 ^ m →
      colexSum r b - colexSum r (b - s) ≤ colexSum r (2 ^ m) - colexSum r (2 ^ m - s)) ∧
    (∀ m₀ m₁ : ℕ, m₁ ≤ m₀ → m₀ + m₁ ≤ 2 ^ m →
      colexSum r m₀ + r * colexSum r m₁ ≤ colexSum r (m₀ + m₁)) := by
  have hr0 : 0 ≤ r := by linarith
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro a b hab
        simp only [pow_zero] at hab
        rcases (by omega : a = 0 ∨ b = 0) with rfl | rfl <;> simp
      · intro b s hsb hbm
        simp only [pow_zero] at hbm ⊢
        rcases (by omega : s = 0 ∨ (s = 1 ∧ b = 1)) with rfl | ⟨rfl, rfl⟩ <;> simp [colexSum_one]
      · intro m₀ m₁ hle hsum
        simp only [pow_zero] at hsum
        have hm1 : m₁ = 0 := by omega
        subst hm1
        simp
    | succ k =>
      have ih_add := (ih k (Nat.lt_succ_self k)).1
      have ih_shift := (ih k (Nat.lt_succ_self k)).2.1
      have ih_down := (ih k (Nat.lt_succ_self k)).2.2
      have h2N : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ', two_mul]
      have hshift : ∀ b s : ℕ, s ≤ b → b ≤ 2 ^ (k + 1) →
          colexSum r b - colexSum r (b - s) ≤
            colexSum r (2 ^ (k + 1)) - colexSum r (2 ^ (k + 1) - s) := by
        intro b s hsb hbm
        by_cases hb1 : b ≤ 2 ^ k
        · have hsub : 2 ^ k - s ≤ 2 ^ k := Nat.sub_le _ _
          have h2Ns : 2 ^ (k + 1) - s = 2 ^ k + (2 ^ k - s) := by omega
          have hih := ih_shift b s hsb hb1
          have hdiff : 0 ≤ colexSum r (2 ^ k) - colexSum r (2 ^ k - s) :=
            sub_nonneg.mpr (colexSum_mono hr0 hsub)
          rw [h2Ns, colexSum_pow_two_add r hsub, h2N, colexSum_pow_two_add r (le_refl _),
            colexSum_pow_two] at *
          nlinarith
        · by_cases hbs1 : 2 ^ k ≤ b - s
          · set b' := b - 2 ^ k
            have hsub_b : b' - s ≤ 2 ^ k := (Nat.sub_le _ _).trans (by omega)
            have hsub_N : 2 ^ k - s ≤ 2 ^ k := Nat.sub_le _ _
            have hcb : colexSum r b = (1 + r) ^ k + r * colexSum r b' := by
              rw [show b = 2 ^ k + b' by omega, colexSum_pow_two_add r (by omega)]
            have hcbs : colexSum r (b - s) = (1 + r) ^ k + r * colexSum r (b' - s) := by
              rw [show b - s = 2 ^ k + (b' - s) by omega, colexSum_pow_two_add r hsub_b]
            have hih := ih_shift b' s (by omega) (by omega)
            rw [hcb, hcbs, show 2 ^ (k + 1) - s = 2 ^ k + (2 ^ k - s) by omega, h2N,
              colexSum_pow_two_add r (le_refl _), colexSum_pow_two_add r hsub_N,
              colexSum_pow_two] at *
            nlinarith
          · by_cases hs1 : s ≤ 2 ^ k
            · set b' := b - 2 ^ k
              have hbs_eq : b - s = (2 ^ k - s) + b' := by omega
              have hbs_le : (2 ^ k - s) + b' ≤ 2 ^ k := by omega
              have hsub_N : 2 ^ k - s ≤ 2 ^ k := Nat.sub_le _ _
              have hcb : colexSum r b = (1 + r) ^ k + r * colexSum r b' := by
                rw [show b = 2 ^ k + b' by omega, colexSum_pow_two_add r (by omega)]
              have hadd_ih := ih_add (2 ^ k - s) b' hbs_le
              have hmono := colexSum_mono hr0 hbs_le
              rw [← hbs_eq] at hadd_ih hmono
              rw [colexSum_pow_two] at hmono
              rw [hcb, show 2 ^ (k + 1) - s = 2 ^ k + (2 ^ k - s) by omega, h2N,
                colexSum_pow_two_add r (le_refl _), colexSum_pow_two_add r hsub_N,
                colexSum_pow_two]
              nlinarith
            · set b' := b - 2 ^ k
              set s' := s - 2 ^ k
              have hcb : colexSum r b = (1 + r) ^ k + r * colexSum r b' := by
                rw [show b = 2 ^ k + b' by omega, colexSum_pow_two_add r (by omega)]
              have hih := ih_shift b' s' (by omega) (by omega)
              have hmono := colexSum_mono hr0 (by omega : b' ≤ 2 ^ k)
              rw [hcb, show b - s = b' - s' by omega,
                show 2 ^ (k + 1) - s = 2 ^ k - s' by omega, h2N,
                colexSum_pow_two_add r (le_refl _), colexSum_pow_two] at *
              nlinarith
      have hdown : ∀ m₀ m₁ : ℕ, m₁ ≤ m₀ → m₀ + m₁ ≤ 2 ^ (k + 1) →
          colexSum r m₀ + r * colexSum r m₁ ≤ colexSum r (m₀ + m₁) := by
        intro m₀ m₁ hle hsum
        by_cases hsumN : m₀ + m₁ ≤ 2 ^ k
        · exact ih_down m₀ m₁ hle hsumN
        · by_cases hm0N : 2 ^ k < m₀
          · set a := m₀ - 2 ^ k
            have ham_le : a + m₁ ≤ 2 ^ k := by omega
            have hm0_val : colexSum r m₀ = (1 + r) ^ k + r * colexSum r a := by
              rw [show m₀ = 2 ^ k + a by omega, colexSum_pow_two_add r (by omega)]
            have hsum_val : colexSum r (m₀ + m₁) = (1 + r) ^ k + r * colexSum r (a + m₁) := by
              rw [show m₀ + m₁ = 2 ^ k + (a + m₁) by omega, colexSum_pow_two_add r ham_le]
            have hadd_ih := ih_add a m₁ ham_le
            rw [hm0_val, hsum_val]
            nlinarith
          · cases k with
            | zero =>
              simp only [pow_zero] at hm0N hsumN
              have hm0_1 : m₀ = 1 := by omega
              have hm1_1 : m₁ = 1 := by omega
              subst hm0_1 hm1_1
              simp
            | succ j =>
              have hN : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ', two_mul]
              set a := m₀ - 2 ^ j
              have ha_le : a ≤ 2 ^ j := by omega
              have hm0_val : colexSum r m₀ = (1 + r) ^ j + r * colexSum r a := by
                rw [show m₀ = 2 ^ j + a by omega, colexSum_pow_two_add r ha_le]
              by_cases hm1H : m₁ ≤ 2 ^ j
              · set t := m₀ + m₁ - 2 ^ (j + 1)
                set d := 2 ^ j - a
                have ht_le : t ≤ 2 ^ (j + 1) := by omega
                have ih_shift_pred := (ih j (by omega)).2.1 m₁ d (by omega) hm1H
                rw [show m₁ - d = t by omega, show 2 ^ j - d = a by omega,
                  colexSum_pow_two] at ih_shift_pred
                have hsum_val :
                    colexSum r (m₀ + m₁) = (1 + r) ^ (j + 1) + r * colexSum r t := by
                  rw [show m₀ + m₁ = 2 ^ (j + 1) + t by omega, colexSum_pow_two_add r ht_le]
                rw [hm0_val, hsum_val, pow_succ]
                nlinarith
              · set b := m₁ - 2 ^ j
                have hab_le : a + b ≤ 2 ^ (j + 1) := by omega
                have hm1_val : colexSum r m₁ = (1 + r) ^ j + r * colexSum r b := by
                  rw [show m₁ = 2 ^ j + b by omega, colexSum_pow_two_add r (by omega)]
                have hsum_val :
                    colexSum r (m₀ + m₁) = (1 + r) ^ (j + 1) + r * colexSum r (a + b) := by
                  rw [show m₀ + m₁ = 2 ^ (j + 1) + (a + b) by omega, colexSum_pow_two_add r hab_le]
                have hdown_ih := ih_down a b (by omega) hab_le
                rw [hm0_val, hm1_val, hsum_val, pow_succ]
                nlinarith
      have hadd : ∀ a b : ℕ, a + b ≤ 2 ^ (k + 1) →
          colexSum r a + colexSum r b ≤ colexSum r (a + b) := by
        intro a b hab
        by_cases hba : b ≤ a
        · have hd := hdown a b hba hab
          have hnn := colexSum_nonneg hr0 b
          nlinarith
        · have hd := hdown b a (by omega) (by omega)
          have hnn := colexSum_nonneg hr0 a
          rw [add_comm a b]
          nlinarith
      exact ⟨hadd, hshift, hdown⟩

/-- Subadditivity of `colexSum r` for weights `1 ≤ r`. -/
theorem colexSum_add_le {r : ℚ} (hr : 1 ≤ r) (a b : ℕ) :
    colexSum r a + colexSum r b ≤ colexSum r (a + b) :=
  (colexSum_joint_bounds hr (a + b)).1 a b (Nat.lt_pow_self (by omega : 1 < 2)).le

/-- Right-shift domination inside `[0, 2 ^ m)` for `colexSum r` when `1 ≤ r`. -/
theorem colexSum_shift_top {r : ℚ} (hr : 1 ≤ r) {m b s : ℕ} (hsb : s ≤ b) (hbm : b ≤ 2 ^ m) :
    colexSum r b - colexSum r (b - s) ≤ colexSum r (2 ^ m) - colexSum r (2 ^ m - s) :=
  (colexSum_joint_bounds hr m).2.1 b s hsb hbm

/-- Down-step compression inequality `colexSum r m₀ + r * colexSum r m₁ ≤ colexSum r (m₀ + m₁)`
for `m₁ ≤ m₀` and `1 ≤ r`. -/
theorem colexSum_down_step {r : ℚ} (hr : 1 ≤ r) {m₀ m₁ : ℕ} (hle : m₁ ≤ m₀) :
    colexSum r m₀ + r * colexSum r m₁ ≤ colexSum r (m₀ + m₁) :=
  (colexSum_joint_bounds hr (m₀ + m₁)).2.2 m₀ m₁ hle (Nat.lt_pow_self (by omega : 1 < 2)).le

/-- Linear ratio upper bound `colexSum r u ≤ (u / 2 ^ m) * (1 + r) ^ m` for `u ≤ 2 ^ m`
and `1 ≤ r`. -/
theorem colexSum_le_ratio_pow {r : ℚ} (hr : 1 ≤ r) {m u : ℕ} (hu : u ≤ 2 ^ m) :
    colexSum r u ≤ (u : ℚ) / (2 ^ m : ℚ) * (1 + r) ^ m := by
  induction m generalizing u with
  | zero =>
    simp only [pow_zero] at hu ⊢
    rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> norm_num
  | succ m ih =>
    have hr0 : 0 ≤ r := by linarith
    have hr1 : 0 ≤ r - 1 := sub_nonneg.mpr hr
    by_cases hum : u ≤ 2 ^ m
    · refine (ih hum).trans ?_
      rw [← sub_nonneg, show (u : ℚ) / (2 : ℚ) ^ (m + 1) * (1 + r) ^ (m + 1) -
          (u : ℚ) / (2 : ℚ) ^ m * (1 + r) ^ m =
          (u : ℚ) * (1 + r) ^ m * (r - 1) / (2 * (2 : ℚ) ^ m) by
        rw [pow_succ, pow_succ]; field_simp; ring]
      positivity
    · set t := u - 2 ^ m
      have ht_le : t ≤ 2 ^ m := by rw [pow_succ'] at hu; omega
      have hu_eq : u = 2 ^ m + t := by omega
      have hstep : colexSum r u ≤ (1 + r) ^ m + r * ((t : ℚ) / (2 : ℚ) ^ m * (1 + r) ^ m) := by
        rw [hu_eq, colexSum_pow_two_add r ht_le]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (ih ht_le) hr0) _
      refine hstep.trans ?_
      have huq : (u : ℚ) = (2 : ℚ) ^ m + (t : ℚ) := by exact_mod_cast hu_eq
      have htm : (0 : ℚ) ≤ (2 : ℚ) ^ m - (t : ℚ) :=
        sub_nonneg.mpr (by exact_mod_cast ht_le)
      rw [← sub_nonneg, show (u : ℚ) / (2 : ℚ) ^ (m + 1) * (1 + r) ^ (m + 1) -
          ((1 + r) ^ m + r * ((t : ℚ) / (2 : ℚ) ^ m * (1 + r) ^ m)) =
          (1 + r) ^ m * (r - 1) * ((2 : ℚ) ^ m - (t : ℚ)) / (2 * (2 : ℚ) ^ m) by
        rw [huq, pow_succ, pow_succ]; field_simp; ring]
      positivity

end ColexSumInequalities

section DownSet

/-- A family $\mathcal{D} \subseteq 2^U$ is a down-set (order ideal) if every subset of a
member of $\mathcal{D}$ also belongs to $\mathcal{D}$. -/
def IsDownSet {α : Type*} (U : Finset α) (𝒟 : Finset (Finset α)) : Prop :=
  𝒟 ⊆ U.powerset ∧ ∀ ⦃A B⦄, A ∈ 𝒟 → B ⊆ A → B ∈ 𝒟

@[simp]
theorem isDownSet_iff {α : Type*} {U : Finset α} {𝒟 : Finset (Finset α)} :
    IsDownSet U 𝒟 ↔ 𝒟 ⊆ U.powerset ∧ ∀ ⦃A B⦄, A ∈ 𝒟 → B ⊆ A → B ∈ 𝒟 :=
  Iff.rfl

/-- A down-set $\mathcal{D} \subseteq 2^U$ satisfies
$\sum_{E \in \mathcal{D}} r^{|E|} \le \mathrm{colexSum}(r, |\mathcal{D}|)$ for every $r \ge 1$. -/
theorem sum_pow_le_colexSum_of_isDownSet {α : Type*}
    {U : Finset α} {𝒟 : Finset (Finset α)} {r : ℚ} (hr : 1 ≤ r)
    (h𝒟 : IsDownSet U 𝒟) :
    ∑ E ∈ 𝒟, r ^ #E ≤ colexSum r #𝒟 := by
  classical
  induction U using Finset.induction_on generalizing 𝒟 with
  | empty =>
    have hsub : 𝒟 ⊆ {∅} := by simpa [powerset_empty] using h𝒟.1
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl <;> simp
  | @insert x U₀ hx ih =>
    let 𝒟₀ : Finset (Finset α) := 𝒟.filter fun A ↦ x ∉ A
    let 𝒟x : Finset (Finset α) := 𝒟.filter fun A ↦ x ∈ A
    let 𝒟₁ : Finset (Finset α) := 𝒟x.image (·.erase x)
    have h𝒟₀ : IsDownSet U₀ 𝒟₀ := by
      refine ⟨fun A hA ↦ mem_powerset.mpr ?_, fun A B hA hBA ↦ ?_⟩
      · rcases mem_filter.mp hA with ⟨hAD, hxA⟩
        exact fun y hy ↦ (mem_insert.mp (mem_powerset.mp (h𝒟.1 hAD) hy)).resolve_left
          fun hyx ↦ hxA (hyx ▸ hy)
      · rcases mem_filter.mp hA with ⟨hAD, hxA⟩
        exact mem_filter.mpr ⟨h𝒟.2 hAD hBA, fun hxB ↦ hxA (hBA hxB)⟩
    have h𝒟₁ : IsDownSet U₀ 𝒟₁ := by
      refine ⟨fun B hB ↦ mem_powerset.mpr ?_, fun A' B hA' hBA' ↦ ?_⟩
      · rcases mem_image.mp hB with ⟨A, hAx, rfl⟩
        intro y hy
        rcases mem_erase.mp hy with ⟨hyx, hyA⟩
        exact (mem_insert.mp (mem_powerset.mp (h𝒟.1 (mem_filter.mp hAx).1) hyA)).resolve_left hyx
      · rcases mem_image.mp hA' with ⟨A, hAx, rfl⟩
        rcases mem_filter.mp hAx with ⟨hAD, hxA⟩
        have hxB : x ∉ B := fun hxB ↦ (mem_erase.mp (hBA' hxB)).1 rfl
        have hsub : insert x B ⊆ A := fun y hy ↦
          (mem_insert.mp hy).elim (fun h ↦ h ▸ hxA) fun hyB ↦ erase_subset x A (hBA' hyB)
        exact mem_image.mpr
          ⟨insert x B, mem_filter.mpr ⟨h𝒟.2 hAD hsub, mem_insert_self x B⟩, erase_insert hxB⟩
    have h𝒟₁_sub : 𝒟₁ ⊆ 𝒟₀ := by
      intro B hB
      rcases mem_image.mp hB with ⟨A, hAx, rfl⟩
      exact mem_filter.mpr ⟨h𝒟.2 (mem_filter.mp hAx).1 (erase_subset x A), notMem_erase x A⟩
    have hinj : Set.InjOn (·.erase x) (𝒟x : Set (Finset α)) := by
      intro A hA B hB hEq
      rw [← insert_erase (mem_filter.mp hA).2, ← insert_erase (mem_filter.mp hB).2]
      exact congrArg (insert x) hEq
    have hcard : #𝒟₀ + #𝒟₁ = #𝒟 := by
      rw [card_image_of_injOn hinj, add_comm]
      exact card_filter_add_card_filter_not (s := 𝒟) (fun A ↦ x ∈ A)
    have hsum_x : r * ∑ E ∈ 𝒟₁, r ^ #E = ∑ A ∈ 𝒟x, r ^ #A := by
      rw [sum_image hinj, mul_sum]
      refine sum_congr rfl fun A hA ↦ ?_
      rw [← pow_succ', card_erase_add_one (mem_filter.mp hA).2]
    have hsum_eq : ∑ E ∈ 𝒟, r ^ #E = ∑ E ∈ 𝒟₀, r ^ #E + r * ∑ E ∈ 𝒟₁, r ^ #E := by
      rw [hsum_x, add_comm]
      exact (sum_filter_add_sum_filter_not 𝒟 (fun A ↦ x ∈ A) (fun E ↦ r ^ #E)).symm
    have hr0 : 0 ≤ r := by linarith
    calc ∑ E ∈ 𝒟, r ^ #E
      _ = ∑ E ∈ 𝒟₀, r ^ #E + r * ∑ E ∈ 𝒟₁, r ^ #E := hsum_eq
      _ ≤ colexSum r #𝒟₀ + r * colexSum r #𝒟₁ :=
        add_le_add (ih h𝒟₀) (mul_le_mul_of_nonneg_left (ih h𝒟₁) hr0)
      _ ≤ colexSum r (#𝒟₀ + #𝒟₁) := colexSum_down_step hr (card_le_card h𝒟₁_sub)
      _ = colexSum r #𝒟 := by rw [hcard]

end DownSet

end Papers.arxiv_2307_03531
