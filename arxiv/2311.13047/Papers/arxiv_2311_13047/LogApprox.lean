module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "On the
   Largest Prime factor of the k-generalized Lucas numbers", arXiv:2311.13047,
   https://arxiv.org/abs/2311.13047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# High-Precision Fixed-Point Logarithm Approximations

This module provides certified fixed-point Machin and Taylor approximations for logarithms and
an integer floor certification lemma used in Section 4 of Batte and Luca (`arXiv:2311.13047v1`).

## Main declarations

- `Papers.arxiv_2311_13047.machinSum`: fixed-point Machin series for
  $2^P \log((m + 1)/(m - 1))$.
- `Papers.arxiv_2311_13047.machinSum_bounds`: rigorous $[-1, 2N + 1]$ error bound for
  `machinSum`.
- `Papers.arxiv_2311_13047.negLogOneSubApprox`: generic fixed-point Taylor series for
  $-2^P \log(1 - r / 2^P)$.
- `Papers.arxiv_2311_13047.negLogOneSubApprox_bounds`: rigorous $[-1, 2N + 1]$ error bound for
  `negLogOneSubApprox`.
- `Papers.arxiv_2311_13047.floor_two_pow_mul_eq_of_bounds`: exact integer floor certification
  $\lfloor 2^b x \rfloor = q$ from $P$-bit enclosures.
-/

public section

open Finset

namespace Papers.arxiv_2311_13047

/-! ### 1. Machin Fixed-Point Series for $\log((m + 1)/(m - 1))$ -/

/-- Tail-recursive step loop accumulating $\sum_{j=0}^{N-1} \lfloor q_j / (2(i + j) + 1) \rfloor$
with $q_{j+1} = \lfloor q_j / m^2 \rfloor$, returning `(sum, q_N)`. -/
@[expose] def machinChunk (m2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, q, acc => (acc, q)
  | n + 1, i, q, acc => machinChunk m2 n (i + 1) (q / m2) (acc + q / (2 * i + 1))

/-- Fixed-point Machin sum approximating $2^P \log((m + 1) / (m - 1))$ using `N` odd powers. -/
@[expose] def machinSum (P m N : ℕ) : ℕ :=
  (machinChunk (m * m) N 0 ((1 <<< (P + 1)) / m) 0).1

private lemma one_shiftLeft_eq (k : ℕ) : (1 : ℕ) <<< k = 2 ^ k := by
  simp [Nat.shiftLeft_eq]

/-- Splitting identity for `machinChunk` across `N₁ + N₂` iterations. -/
theorem machinChunk_add (m2 : ℕ) :
    ∀ (N₁ N₂ i q acc : ℕ),
      machinChunk m2 (N₁ + N₂) i q acc =
        let p := machinChunk m2 N₁ i q acc
        machinChunk m2 N₂ (i + N₁) p.2 p.1
  | 0, N₂, i, q, acc => by simp [machinChunk]
  | n + 1, N₂, i, q, acc => by
    rw [Nat.succ_add, machinChunk, machinChunk, machinChunk_add m2 n N₂ (i + 1)]
    have hidx : i + 1 + n = i + (n + 1) := by omega
    rw [hidx]

private lemma machinChunk_fst_eq_add_sum (P m : ℕ) :
    ∀ (N i acc : ℕ),
      (machinChunk (m * m) N i ((2 * 2 ^ P) / m ^ (2 * i + 1)) acc).1 =
        acc + ∑ j ∈ range N, ((2 * 2 ^ P) / m ^ (2 * (i + j) + 1)) / (2 * (i + j) + 1)
  | 0, _, acc => by simp [machinChunk]
  | n + 1, i, acc => by
    rw [machinChunk, sum_range_succ']
    have hdiv : ((2 * 2 ^ P) / m ^ (2 * i + 1)) / (m * m) =
        (2 * 2 ^ P) / m ^ (2 * (i + 1) + 1) := by
      rw [Nat.div_div_eq_div_mul,
        show m ^ (2 * i + 1) * (m * m) = m ^ (2 * (i + 1) + 1) by ring]
    rw [hdiv, machinChunk_fst_eq_add_sum P m n (i + 1)]
    have h0 : 2 * (i + 0) + 1 = 2 * i + 1 := by omega
    rw [h0]
    have hsum : ∑ j ∈ range n, 2 * 2 ^ P / m ^ (2 * (i + 1 + j) + 1) / (2 * (i + 1 + j) + 1) =
        ∑ j ∈ range n, 2 * 2 ^ P / m ^ (2 * (i + (j + 1)) + 1) / (2 * (i + (j + 1)) + 1) := by
      refine sum_congr rfl fun j _ ↦ ?_
      have hj : 2 * (i + 1 + j) + 1 = 2 * (i + (j + 1)) + 1 := by omega
      rw [hj]
    rw [hsum]
    ring

private lemma odd_taylor_sum_eq (x : ℝ) (N : ℕ) :
    ∑ k ∈ range (2 * N), (x ^ (k + 1) / (k + 1) - (-x) ^ (k + 1) / (k + 1)) =
      ∑ j ∈ range N, 2 * x ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    have h1 : (-x) ^ (2 * n + 1) = -(x ^ (2 * n + 1)) := by
      rw [pow_add, pow_mul, neg_sq, pow_one]; ring
    have h2 : (-x) ^ ((2 * n + 1) + 1) = x ^ ((2 * n + 1) + 1) := by
      rw [show (2 * n + 1) + 1 = 2 * (n + 1) by omega, pow_mul, neg_sq, ← pow_mul]
    have hterm1 : x ^ (2 * n + 1) / ((2 * n : ℕ) + 1 : ℝ) -
        (-x) ^ (2 * n + 1) / ((2 * n : ℕ) + 1 : ℝ) =
          2 * x ^ (2 * n + 1) / (2 * (n : ℝ) + 1) := by
      rw [h1, Nat.cast_mul, Nat.cast_ofNat]; ring
    have hterm2 : x ^ ((2 * n + 1) + 1) / ((2 * n + 1 : ℕ) + 1 : ℝ) -
        (-x) ^ ((2 * n + 1) + 1) / ((2 * n + 1 : ℕ) + 1 : ℝ) = 0 := by
      rw [h2, sub_self]
    rw [hterm1, hterm2, add_zero]

private lemma abs_log_div_sub_odd_sum_le {m : ℕ} (hm : 3 ≤ m) (N : ℕ) :
    |Real.log (((m : ℝ) + 1) / ((m : ℝ) - 1)) -
      ∑ j ∈ range N, 2 / ((2 * (j : ℝ) + 1) * (m : ℝ) ^ (2 * j + 1))| ≤
        2 / (((m : ℝ) - 1) * (m : ℝ) ^ (2 * N)) := by
  set x : ℝ := 1 / (m : ℝ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hx_pos : 0 < x := one_div_pos.mpr hm_pos
  have hx_lt1 : x < 1 := (div_lt_one hm_pos).mpr (by linarith)
  have hx_abs : |x| = x := abs_of_pos hx_pos
  have hnx_abs : |-x| = x := by rw [abs_neg, hx_abs]
  have h1 : |(∑ k ∈ range (2 * N), x ^ (k + 1) / (k + 1)) + Real.log (1 - x)| ≤
      x ^ (2 * N + 1) / (1 - x) := by
    have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [hx_abs]; exact hx_lt1) (2 * N)
    rwa [hx_abs] at h
  have h2 : |(∑ k ∈ range (2 * N), (-x) ^ (k + 1) / (k + 1)) + Real.log (1 + x)| ≤
      x ^ (2 * N + 1) / (1 - x) := by
    have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [hnx_abs]; exact hx_lt1) (2 * N)
    rwa [hnx_abs, sub_neg_eq_add] at h
  have hlog_eq : Real.log (1 + x) - Real.log (1 - x) =
      Real.log (((m : ℝ) + 1) / ((m : ℝ) - 1)) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    congr 1
    dsimp [x]
    field_simp [hm_pos.ne', (by linarith : (m : ℝ) - 1 ≠ 0)]
  have hsum_eq : ∑ j ∈ range N, 2 * x ^ (2 * j + 1) / (2 * (j : ℝ) + 1) =
      ∑ j ∈ range N, 2 / ((2 * (j : ℝ) + 1) * (m : ℝ) ^ (2 * j + 1)) := by
    refine sum_congr rfl fun j _ ↦ ?_
    dsimp [x]
    rw [one_div_pow]
    field_simp [pow_ne_zero (2 * j + 1) hm_pos.ne']
  have hdiff : Real.log (((m : ℝ) + 1) / ((m : ℝ) - 1)) -
      ∑ j ∈ range N, 2 / ((2 * (j : ℝ) + 1) * (m : ℝ) ^ (2 * j + 1)) =
        (((∑ k ∈ range (2 * N), (-x) ^ (k + 1) / (k + 1)) + Real.log (1 + x)) -
          ((∑ k ∈ range (2 * N), x ^ (k + 1) / (k + 1)) + Real.log (1 - x))) := by
    rw [← hlog_eq, ← hsum_eq, ← odd_taylor_sum_eq x N, sum_sub_distrib]
    ring
  have hrhs_eq : 2 * (x ^ (2 * N + 1) / (1 - x)) = 2 / (((m : ℝ) - 1) * (m : ℝ) ^ (2 * N)) := by
    dsimp [x]
    rw [pow_succ, one_div_pow]
    field_simp [hm_pos.ne', (by linarith : (m : ℝ) - 1 ≠ 0), (by linarith : 1 - 1 / (m : ℝ) ≠ 0)]
  rw [hdiff, ← hrhs_eq]
  calc |((∑ k ∈ range (2 * N), (-x) ^ (k + 1) / (k + 1)) + Real.log (1 + x)) -
        ((∑ k ∈ range (2 * N), x ^ (k + 1) / (k + 1)) + Real.log (1 - x))|
      ≤ |(∑ k ∈ range (2 * N), (-x) ^ (k + 1) / (k + 1)) + Real.log (1 + x)| +
          |(∑ k ∈ range (2 * N), x ^ (k + 1) / (k + 1)) + Real.log (1 - x)| := abs_sub _ _
    _ ≤ x ^ (2 * N + 1) / (1 - x) + x ^ (2 * N + 1) / (1 - x) := add_le_add h2 h1
    _ = 2 * (x ^ (2 * N + 1) / (1 - x)) := by ring

private lemma nat_div_div_bounds (A B C : ℕ) (hB : 0 < B) (hC : 0 < C) :
    (((A / B) / C : ℕ) : ℝ) ≤ (A : ℝ) / ((B : ℝ) * (C : ℝ)) ∧
      (A : ℝ) / ((B : ℝ) * (C : ℝ)) ≤ (((A / B) / C : ℕ) : ℝ) + 2 := by
  have hBC_pos : (0 : ℝ) < (B : ℝ) * (C : ℝ) := by positivity
  rw [Nat.div_div_eq_div_mul]
  set q : ℕ := A / (B * C)
  have hle : q * (B * C) ≤ A := Nat.div_mul_le_self A (B * C)
  have hlt : A < (q + 1) * (B * C) := by
    rw [add_one_mul]
    exact Nat.lt_div_mul_add (mul_pos hB hC)
  constructor
  · rw [le_div_iff₀ hBC_pos]
    exact_mod_cast hle
  · rw [div_le_iff₀ hBC_pos]
    have hltR : (A : ℝ) < ((q : ℝ) + 1) * ((B : ℝ) * (C : ℝ)) := by exact_mod_cast hlt
    nlinarith

/-- Rigorous fixed-point error bound for `machinSum P m N`: if $m \ge 3$ and
$1 \ll (P + 1) \le (m - 1) \cdot m^{2N}$, then `machinSum P m N` approximates
$2^P \log((m + 1)/(m - 1))$ within $[-1, 2N + 1]$. -/
theorem machinSum_bounds {P m N : ℕ} (hm : 3 ≤ m)
    (htail : (1 <<< (P + 1)) ≤ (m - 1) * m ^ (2 * N)) :
    (machinSum P m N : ℝ) - 1 ≤ (2 : ℝ) ^ P * Real.log (((m : ℝ) + 1) / ((m : ℝ) - 1)) ∧
      (2 : ℝ) ^ P * Real.log (((m : ℝ) + 1) / ((m : ℝ) - 1)) ≤
        (machinSum P m N : ℝ) + (2 * (N : ℝ) + 1) := by
  have hm_pos : 0 < m := by omega
  have hshift : (1 : ℕ) <<< (P + 1) = 2 * 2 ^ P := by
    rw [one_shiftLeft_eq, pow_succ']
  have hloop := machinChunk_fst_eq_add_sum P m N 0 0
  simp only [Nat.mul_zero, zero_add, pow_one] at hloop
  have hms : (machinSum P m N : ℝ) =
      ∑ j ∈ range N, (((2 * 2 ^ P / m ^ (2 * j + 1)) / (2 * j + 1) : ℕ) : ℝ) := by
    rw [machinSum, hshift, hloop, Nat.cast_sum]
  set S_exact : ℝ :=
    ∑ j ∈ range N, (2 * (2 : ℝ) ^ P) / ((m : ℝ) ^ (2 * j + 1) * (2 * (j : ℝ) + 1))
  have hS_eq : S_exact =
      (2 : ℝ) ^ P * ∑ j ∈ range N, 2 / ((2 * (j : ℝ) + 1) * (m : ℝ) ^ (2 * j + 1)) := by
    dsimp [S_exact]
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  have hfloor_le : (machinSum P m N : ℝ) ≤ S_exact := by
    rw [hms]; dsimp [S_exact]
    refine sum_le_sum fun j _ ↦ ?_
    have hb := (nat_div_div_bounds (2 * 2 ^ P) (m ^ (2 * j + 1)) (2 * j + 1)
      (pow_pos hm_pos _) (by omega)).1
    simpa [Nat.cast_mul, Nat.cast_pow] using hb
  have hfloor_ge : S_exact ≤ (machinSum P m N : ℝ) + 2 * (N : ℝ) := by
    rw [hms]; dsimp [S_exact]
    calc ∑ j ∈ range N, (2 * (2 : ℝ) ^ P) / ((m : ℝ) ^ (2 * j + 1) * (2 * (j : ℝ) + 1))
        ≤ ∑ j ∈ range N, ((((2 * 2 ^ P / m ^ (2 * j + 1)) / (2 * j + 1) : ℕ) : ℝ) + 2) := by
          refine sum_le_sum fun j _ ↦ ?_
          have hb := (nat_div_div_bounds (2 * 2 ^ P) (m ^ (2 * j + 1)) (2 * j + 1)
            (pow_pos hm_pos _) (by omega)).2
          simpa [Nat.cast_mul, Nat.cast_pow] using hb
      _ = (∑ j ∈ range N, (((2 * 2 ^ P / m ^ (2 * j + 1)) / (2 * j + 1) : ℕ) : ℝ)) +
            2 * (N : ℝ) := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring
  have hrem := abs_log_div_sub_odd_sum_le hm N
  have hmul_rem : |(2 : ℝ) ^ P * Real.log (((m : ℝ) + 1) / ((m : ℝ) - 1)) - S_exact| ≤
      (2 : ℝ) ^ P * (2 / (((m : ℝ) - 1) * (m : ℝ) ^ (2 * N))) := by
    have h1 := mul_le_mul_of_nonneg_left hrem (pow_nonneg zero_le_two P)
    have hid : |(2 : ℝ) ^ P * Real.log (((m : ℝ) + 1) / ((m : ℝ) - 1)) - S_exact| =
        (2 : ℝ) ^ P * |Real.log (((m : ℝ) + 1) / ((m : ℝ) - 1)) -
          ∑ j ∈ range N, 2 / ((2 * (j : ℝ) + 1) * (m : ℝ) ^ (2 * j + 1))| := by
      rw [hS_eq, ← mul_sub, abs_mul, abs_of_pos (pow_pos two_pos P)]
    rwa [← hid] at h1
  have hrem_le1 : (2 : ℝ) ^ P * (2 / (((m : ℝ) - 1) * (m : ℝ) ^ (2 * N))) ≤ 1 := by
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hden_pos : 0 < ((m : ℝ) - 1) * (m : ℝ) ^ (2 * N) :=
      mul_pos hm1_pos (pow_pos (Nat.cast_pos.mpr hm_pos) _)
    rw [mul_div_assoc', div_le_one hden_pos]
    have htail' : 2 * 2 ^ P ≤ (m - 1) * m ^ (2 * N) := by rwa [hshift] at htail
    have htailR : (2 : ℝ) * (2 : ℝ) ^ P ≤ ((m - 1 : ℕ) : ℝ) * (m : ℝ) ^ (2 * N) := by
      exact_mod_cast htail'
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at htailR
    linarith
  have habs := abs_le.mp (hmul_rem.trans hrem_le1)
  constructor <;> linarith

/-! ### 2. Generic Fixed-Point Taylor Series for $-\log(1 - r / 2^P)$ -/

/-- Tail-recursive fixed-point loop accumulating $\sum_{k=0}^{N-1} \lfloor q_k / (i + k) \rfloor$
with $q_{k+1} = \lfloor (q_k \cdot r) / S \rfloor$. -/
@[expose] def taylorSubLoopTR (S r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | n + 1, i, q, acc => taylorSubLoopTR S r n (i + 1) ((q * r) / S) (acc + q / i)

/-- Fixed-point numerator approximating $-2^P \log(1 - r / 2^P)$ using `N` Taylor terms. -/
@[expose] def negLogOneSubApprox (P r N : ℕ) : ℕ :=
  taylorSubLoopTR (1 <<< P) r N 1 r 0

private lemma nat_div_bounds (A B : ℕ) (hB : 0 < B) :
    ((A / B : ℕ) : ℝ) ≤ (A : ℝ) / (B : ℝ) ∧
      (A : ℝ) / (B : ℝ) ≤ ((A / B : ℕ) : ℝ) + 1 := by
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  set q : ℕ := A / B
  have hle : q * B ≤ A := Nat.div_mul_le_self A B
  have hlt : A < (q + 1) * B := by
    rw [add_one_mul]
    exact Nat.lt_div_mul_add hB
  constructor
  · rw [le_div_iff₀ hB_pos]; exact_mod_cast hle
  · rw [div_le_iff₀ hB_pos]
    have hltR : (A : ℝ) < ((q : ℝ) + 1) * (B : ℝ) := by exact_mod_cast hlt
    nlinarith

private lemma taylorSubLoopTR_bounds (S r : ℕ) (hS : 0 < S) (hr : r ≤ S) :
    ∀ (N i acc : ℕ), 1 ≤ i → ∀ (q : ℕ) (X : ℝ),
      (q : ℝ) ≤ X → X ≤ (q : ℝ) + (i : ℝ) - 1 →
      (taylorSubLoopTR S r N i q acc : ℝ) ≤
          (acc : ℝ) + ∑ k ∈ range N, (X * ((r : ℝ) / S) ^ k) / ((i : ℝ) + k) ∧
        (acc : ℝ) + ∑ k ∈ range N, (X * ((r : ℝ) / S) ^ k) / ((i : ℝ) + k) ≤
          (taylorSubLoopTR S r N i q acc : ℝ) + 2 * (N : ℝ)
  | 0, _, acc, _, _, _, _, _ => by simp [taylorSubLoopTR]
  | n + 1, i, acc, hi, q, X, hq_le, hX_le => by
    rw [taylorSubLoopTR, sum_range_succ']
    have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
    have hrS_nn : 0 ≤ (r : ℝ) / S := div_nonneg (Nat.cast_nonneg r) hS_pos.le
    have hrS_le1 : (r : ℝ) / S ≤ 1 := (div_le_one hS_pos).mpr (by exact_mod_cast hr)
    set q' : ℕ := (q * r) / S
    set X' : ℝ := X * ((r : ℝ) / S)
    have hdiv_S := nat_div_bounds (q * r) S hS
    have hqr_cast : ((q * r : ℕ) : ℝ) / (S : ℝ) = (q : ℝ) * ((r : ℝ) / S) := by
      rw [Nat.cast_mul, mul_div_assoc]
    have hq'_le : (q' : ℝ) ≤ X' :=
      hdiv_S.1.trans (by rw [hqr_cast]; exact mul_le_mul_of_nonneg_right hq_le hrS_nn)
    have hX'_le : X' ≤ (q' : ℝ) + ((i + 1 : ℕ) : ℝ) - 1 := by
      have h1 : X' ≤ ((q : ℝ) + (i : ℝ) - 1) * ((r : ℝ) / S) :=
        mul_le_mul_of_nonneg_right hX_le hrS_nn
      have h2 : (q : ℝ) * ((r : ℝ) / S) ≤ (q' : ℝ) + 1 := by
        have hd := hdiv_S.2
        rwa [hqr_cast] at hd
      have hi1_nn : 0 ≤ (i : ℝ) - 1 := by
        have : (1 : ℝ) ≤ i := by exact_mod_cast hi
        linarith
      have h3 : ((i : ℝ) - 1) * ((r : ℝ) / S) ≤ (i : ℝ) - 1 :=
        mul_le_of_le_one_right hi1_nn hrS_le1
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have ih :=
      taylorSubLoopTR_bounds S r hS hr n (i + 1) (acc + q / i) (by omega) q' X' hq'_le hX'_le
    have hsum_eq : ∑ k ∈ range n, (X' * ((r : ℝ) / S) ^ k) / (((i + 1 : ℕ) : ℝ) + k) =
        ∑ k ∈ range n, (X * ((r : ℝ) / S) ^ (k + 1)) / ((i : ℝ) + ((k + 1 : ℕ) : ℝ)) := by
      refine sum_congr rfl fun k _ ↦ ?_
      dsimp [X']
      rw [pow_succ', Nat.cast_add, Nat.cast_add, Nat.cast_one]
      ring
    rw [hsum_eq, Nat.cast_add] at ih
    have hdiv_i := nat_div_bounds q i (by omega)
    have h0_le : ((q / i : ℕ) : ℝ) ≤ (X * ((r : ℝ) / S) ^ 0) / ((i : ℝ) + (0 : ℕ)) := by
      simp only [pow_zero, mul_one, Nat.cast_zero, add_zero]
      exact hdiv_i.1.trans (div_le_div_of_nonneg_right hq_le hi_pos.le)
    have h0_ge : (X * ((r : ℝ) / S) ^ 0) / ((i : ℝ) + (0 : ℕ)) ≤ ((q / i : ℕ) : ℝ) + 2 := by
      simp only [pow_zero, mul_one, Nat.cast_zero, add_zero]
      have hX_div : X / (i : ℝ) ≤ (q : ℝ) / (i : ℝ) + 1 := by
        rw [div_add_one hi_pos.ne']
        exact div_le_div_of_nonneg_right (by linarith) hi_pos.le
      linarith [hdiv_i.2]
    rw [Nat.cast_add, Nat.cast_one]
    exact ⟨by linarith [ih.1, h0_le], by linarith [ih.2, h0_ge]⟩

/-- Certified fixed-point Taylor bound for `negLogOneSubApprox P r N`: if $r < 1 \ll P$ and
$r^{N+1} \cdot (1 \ll P) \le ((1 \ll P) - r) \cdot (1 \ll P)^N$, then
`negLogOneSubApprox P r N` approximates $-2^P \log(1 - r / 2^P)$ within $[-1, 2N + 1]$. -/
theorem negLogOneSubApprox_bounds {P r N : ℕ} (hr : r < 1 <<< P)
    (htail : r ^ (N + 1) * (1 <<< P) ≤ ((1 <<< P) - r) * (1 <<< P) ^ N) :
    (negLogOneSubApprox P r N : ℝ) - 1 ≤ -(2 : ℝ) ^ P * Real.log (1 - (r : ℝ) / (2 : ℝ) ^ P) ∧
      -(2 : ℝ) ^ P * Real.log (1 - (r : ℝ) / (2 : ℝ) ^ P) ≤
        (negLogOneSubApprox P r N : ℝ) + (2 * (N : ℝ) + 1) := by
  set S : ℕ := 1 <<< P
  have hS_eq : S = 2 ^ P := one_shiftLeft_eq P
  have hS_pos : 0 < S := hS_eq ▸ pow_pos (by decide) P
  have hSR_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS_pos
  have hSR_eq : (S : ℝ) = (2 : ℝ) ^ P := by rw [hS_eq, Nat.cast_pow, Nat.cast_ofNat]
  set x : ℝ := (r : ℝ) / S
  have hx_nn : 0 ≤ x := div_nonneg (Nat.cast_nonneg r) hSR_pos.le
  have hx_lt1 : x < 1 := (div_lt_one hSR_pos).mpr (by exact_mod_cast hr)
  have hx_abs : |x| = x := abs_of_nonneg hx_nn
  have hloop :=
    taylorSubLoopTR_bounds S r hS_pos hr.le N 1 0 le_rfl r (r : ℝ) le_rfl (by norm_num)
  simp only [Nat.cast_zero, zero_add] at hloop
  have hsum_eq : ∑ k ∈ range N, ((r : ℝ) * ((r : ℝ) / S) ^ k) / (((1 : ℕ) : ℝ) + k) =
      (S : ℝ) * ∑ k ∈ range N, x ^ (k + 1) / (k + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    dsimp [x]
    rw [Nat.cast_one, pow_succ', add_comm (1 : ℝ) (k : ℝ)]
    field_simp [hSR_pos.ne']
  rw [hsum_eq] at hloop
  have hrem := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [hx_abs]; exact hx_lt1) N
  rw [hx_abs] at hrem
  have hmul_rem : |(S : ℝ) * (∑ k ∈ range N, x ^ (k + 1) / (k + 1)) + (S : ℝ) * Real.log (1 - x)| ≤
      (S : ℝ) * (x ^ (N + 1) / (1 - x)) := by
    have h1 := mul_le_mul_of_nonneg_left hrem hSR_pos.le
    have hid : |(S : ℝ) * (∑ k ∈ range N, x ^ (k + 1) / (k + 1)) + (S : ℝ) * Real.log (1 - x)| =
        (S : ℝ) * |(∑ k ∈ range N, x ^ (k + 1) / (k + 1)) + Real.log (1 - x)| := by
      rw [← mul_add, abs_mul, abs_of_pos hSR_pos]
    rwa [← hid] at h1
  have hrem_le1 : (S : ℝ) * (x ^ (N + 1) / (1 - x)) ≤ 1 := by
    have h1mx_pos : 0 < 1 - x := sub_pos.mpr hx_lt1
    have hSN_pos : (0 : ℝ) < (S : ℝ) ^ N := pow_pos hSR_pos N
    rw [mul_div_assoc', div_le_one h1mx_pos]
    have h1 : (S : ℝ) * x ^ (N + 1) = (r : ℝ) ^ (N + 1) / (S : ℝ) ^ N := by
      dsimp [x]
      rw [div_pow, mul_div_assoc', div_eq_div_iff (pow_ne_zero (N + 1) hSR_pos.ne') hSN_pos.ne',
        pow_succ']
      ring
    have htailR : (r : ℝ) ^ (N + 1) * (S : ℝ) ≤ ((S - r : ℕ) : ℝ) * (S : ℝ) ^ N := by
      exact_mod_cast htail
    have hsubR : (1 - x) * (S : ℝ) ^ N = ((S - r : ℕ) : ℝ) * (S : ℝ) ^ N / (S : ℝ) := by
      dsimp [x]
      rw [Nat.cast_sub hr.le]
      field_simp [hSR_pos.ne']
    rw [h1, div_le_iff₀ hSN_pos, hsubR, le_div_iff₀ hSR_pos]
    exact htailR
  have habs := abs_le.mp (hmul_rem.trans hrem_le1)
  have h1 : (negLogOneSubApprox P r N : ℝ) - 1 ≤ -(S : ℝ) * Real.log (1 - x) ∧
      -(S : ℝ) * Real.log (1 - x) ≤ (negLogOneSubApprox P r N : ℝ) + (2 * (N : ℝ) + 1) := by
    rw [negLogOneSubApprox]
    constructor <;> linarith [hloop.1, hloop.2, habs.1, habs.2]
  simpa only [x, hSR_eq] using h1

/-! ### 3. Integer Floor Certification from $P$-Bit Enclosures -/

/-- Certifies $\lfloor 2^b x \rfloor = q$ whenever $2^P x \in [A, B]$ with $b \le P$ and both
$\lfloor A / 2^{P - b} \rfloor$ and $\lfloor B / 2^{P - b} \rfloor$ equal $q$. -/
theorem floor_two_pow_mul_eq_of_bounds {P b : ℕ} {x : ℝ} {A B q : ℤ} (hb : b ≤ P)
    (hlo : (A : ℝ) ≤ (2 : ℝ) ^ P * x) (hhi : (2 : ℝ) ^ P * x ≤ (B : ℝ))
    (hq_lo : q * ((1 : ℤ) <<< (P - b)) ≤ A) (hq_hi : B < (q + 1) * ((1 : ℤ) <<< (P - b))) :
    ⌊(2 : ℝ) ^ b * x⌋ = q := by
  have hpow : (2 : ℝ) ^ P = (2 : ℝ) ^ (P - b) * (2 : ℝ) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel hb]
  have hsh : ((1 : ℤ) <<< (P - b) : ℝ) = (2 : ℝ) ^ (P - b) := by
    have : (1 : ℤ) <<< (P - b) = ((1 <<< (P - b) : ℕ) : ℤ) := by
      simp [Int.shiftLeft_eq, Nat.shiftLeft_eq]
    rw [this, one_shiftLeft_eq, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have hd_pos : (0 : ℝ) < (2 : ℝ) ^ (P - b) := pow_pos two_pos (P - b)
  rw [Int.floor_eq_iff]
  constructor
  · have hqR : (q : ℝ) * (2 : ℝ) ^ (P - b) ≤ (A : ℝ) := by
      have h1 : ((q * ((1 : ℤ) <<< (P - b)) : ℤ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast hq_lo
      rwa [Int.cast_mul, hsh] at h1
    have h2 : (q : ℝ) * (2 : ℝ) ^ (P - b) ≤ (2 : ℝ) ^ (P - b) * ((2 : ℝ) ^ b * x) := by
      linarith [show (2 : ℝ) ^ P * x = (2 : ℝ) ^ (P - b) * ((2 : ℝ) ^ b * x) by rw [hpow]; ring]
    exact le_of_mul_le_mul_left (by linarith) hd_pos
  · have hqR : (B : ℝ) < ((q : ℝ) + 1) * (2 : ℝ) ^ (P - b) := by
      have h1 : (B : ℝ) < (((q + 1) * ((1 : ℤ) <<< (P - b)) : ℤ) : ℝ) := by exact_mod_cast hq_hi
      rwa [Int.cast_mul, Int.cast_add, Int.cast_one, hsh] at h1
    have h2 : (2 : ℝ) ^ (P - b) * ((2 : ℝ) ^ b * x) < ((q : ℝ) + 1) * (2 : ℝ) ^ (P - b) := by
      linarith [show (2 : ℝ) ^ P * x = (2 : ℝ) ^ (P - b) * ((2 : ℝ) ^ b * x) by rw [hpow]; ring]
    nlinarith

end Papers.arxiv_2311_13047
