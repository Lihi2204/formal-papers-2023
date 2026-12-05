module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser,
   "Log-Concavity of Infinite Product and Infinite Sum Generating Functions", arXiv:2302.13327
   (v1), https://arxiv.org/abs/2302.13327v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2302_13327.Defs
public import Papers.arxiv_2302_13327.GeometricBounds

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Log-Concavity Theorem for Geometric Generating Series

This module proves the automatic bound $r < 1$ from $q^{g_0}(2) \ge 2$ and proves the main
log-concavity dichotomy theorem (`hauptsatzneu`) characterizing log-concavity and exception sets
of $q^{g_d}(n)$ for $n \ge 3$ and $d > D^g(n)$ across all residue classes modulo $3$ under
standard Lean axioms.

## Main declarations

- `r_lt_one_of_geomCoeff_bound`: proves $r < 1$ automatically from $r > 0$, $g_d(1) = 1$, the
  growth condition, and $q^{g_0}(n) \le r^{-n}$ via $r^2 \le 1 / 2$.
- `hauptsatzneu_isStrictLogConcaveAt_of_mod_ne_one`: strict log-concavity of $q^{g_d}$ at
  $n \ge 3$ when $n \not\equiv 1 \pmod 3$ and $d > D^g(n)$.
- `hauptsatzneu_div_lt_one_iff`, `hauptsatzneu_mem_exceptionSet_iff`,
  `hauptsatzneu_isLogConcaveAt_iff`: main dichotomy characterizations for $n \ge 3$ and
  $d > D^g(n)$.

## Source correspondence

- `main.tex`:
  - Section 1.3, Theorem 1.1 (`\label{hauptsatzneu}`, `main.tex:495-569`) and Section 2.2
    (`main.tex:943-1125`): `r_lt_one_of_geomCoeff_bound`,
    `hauptsatzneu_isStrictLogConcaveAt_of_mod_ne_one`, `hauptsatzneu_div_lt_one_iff`,
    `hauptsatzneu_mem_exceptionSet_iff`, `hauptsatzneu_isLogConcaveAt_iff`.

## Formalization notes

In `main.tex`, the proof of Theorem 1.1 for $n \equiv 2 \pmod 3$
with $n \ge 11$ invokes Lemma 2.2 with $(5/6)^d$; using the sharp repaired bound
`geomCoeff_mod_one_ge_ten_le_refined` from `GeometricBounds.lean`, the argument adapts cleanly
with $(8/9)^d$ in place of $(5/6)^d$. Moreover, the hypothesis $r \le 1$ stated in Theorem 1.1
is redundant and follows automatically (`r < 1`) via `r_lt_one_of_geomCoeff_bound`.
-/

public section

namespace Papers.arxiv_2302_13327

/-! ### 1. Automatic Radius Bound and Residue-Class Estimates (`hauptsatzneu`) -/

private lemma pow_le_of_hcond {g : ℕ → ℕ → ℝ}
    (hcond : ∀ d m, 1 ≤ m → 0 ≤ g d m - (m : ℝ) ^ d ∧
      g d m - (m : ℝ) ^ d ≤ (g 0 m - 1) * ((m : ℝ) - 1) ^ d)
    (d : ℕ) {m : ℕ} (hm : 1 ≤ m) : (m : ℝ) ^ d ≤ g d m :=
  sub_nonneg.mp (hcond d m hm).1

private lemma one_le_g_zero {g : ℕ → ℕ → ℝ}
    (hcond : ∀ d m, 1 ≤ m → 0 ≤ g d m - (m : ℝ) ^ d ∧
      g d m - (m : ℝ) ^ d ≤ (g 0 m - 1) * ((m : ℝ) - 1) ^ d)
    {m : ℕ} (hm : 1 ≤ m) : (1 : ℝ) ≤ g 0 m := by
  simpa using pow_le_of_hcond hcond 0 hm

private lemma r_sq_le_half {g : ℕ → ℕ → ℝ} (hg1 : ∀ d, g d 1 = 1)
    (hcond : ∀ d n, 1 ≤ n → 0 ≤ g d n - (n : ℝ) ^ d ∧
      g d n - (n : ℝ) ^ d ≤ (g 0 n - 1) * ((n : ℝ) - 1) ^ d)
    {r : ℝ} (hr_pos : 0 < r)
    (hr_bound : ∀ n, 1 ≤ n → geomCoeff (g 0) n ≤ r ^ (-(n : ℤ))) :
    r ^ 2 ≤ 1 / 2 := by
  have hq2 : (2 : ℝ) ≤ geomCoeff (g 0) 2 := by
    rw [geomCoeff_two, hg1 0]
    have hg2 := one_le_g_zero hcond (by decide : 1 ≤ 2)
    linarith
  have hrb := hr_bound 2 (by decide)
  rw [zpow_neg, zpow_natCast] at hrb
  have hle_inv : (2 : ℝ) ≤ (r ^ 2)⁻¹ := hq2.trans hrb
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  have hmul : 2 * r ^ 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hle_inv hr2_pos.le
    rwa [inv_mul_cancel₀ hr2_pos.ne'] at h
  linarith

/-- Under $g_d(1) = 1$, the growth condition, $r > 0$, and $q^{g_0}(n) \le r^{-n}$ for all
$n \ge 1$, the lower bound $q^{g_0}(2) \ge 2$ forces $r^2 \le 1 / 2$ and hence $r < 1$. -/
theorem r_lt_one_of_geomCoeff_bound {g : ℕ → ℕ → ℝ} (hg1 : ∀ d, g d 1 = 1)
    (hcond : ∀ d n, 1 ≤ n → 0 ≤ g d n - (n : ℝ) ^ d ∧
      g d n - (n : ℝ) ^ d ≤ (g 0 n - 1) * ((n : ℝ) - 1) ^ d)
    {r : ℝ} (hr_pos : 0 < r)
    (hr_bound : ∀ n, 1 ≤ n → geomCoeff (g 0) n ≤ r ^ (-(n : ℤ))) :
    r < 1 := by
  have hr2 := r_sq_le_half hg1 hcond hr_pos hr_bound
  nlinarith

private lemma logb_rpow_zpow_eq {r : ℝ} (hr_pos : 0 < r) (k : ℤ) :
    Real.logb (9 / 8) (r ^ k) = (k : ℝ) * Real.logb (9 / 8) r := by
  rw [← Real.rpow_intCast r k, Real.logb_rpow_eq_mul_logb_of_pos hr_pos]

private lemma hauptsatzneu_mod_zero {g : ℕ → ℕ → ℝ}
    (hcond : ∀ d n, 1 ≤ n → 0 ≤ g d n - (n : ℝ) ^ d ∧
      g d n - (n : ℝ) ^ d ≤ (g 0 n - 1) * ((n : ℝ) - 1) ^ d)
    {r : ℝ} (hr_pos : 0 < r)
    (hr_bound : ∀ n, 1 ≤ n → geomCoeff (g 0) n ≤ r ^ (-(n : ℤ)))
    {n d : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 0) (hd : thresholdD (g 0) r n < (d : ℝ)) :
    IsStrictLogConcaveAt (geomCoeff (g d)) n := by
  rw [thresholdD_of_mod_zero (g 0) r hmod] at hd
  have hlog : Real.logb (9 / 8) (r ^ (-(2 * n : ℤ))) = -2 * Real.logb (9 / 8) r * (n : ℝ) := by
    rw [logb_rpow_zpow_eq hr_pos]
    push_cast
    ring
  rw [← hlog, Real.logb_lt_iff_lt_rpow (by norm_num) (zpow_pos hr_pos _),
    Real.rpow_natCast] at hd
  have hzpow : r ^ (-(2 * n : ℤ)) = r ^ (-((n - 1 : ℕ) : ℤ)) * r ^ (-((n + 1 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ hr_pos.ne']
    congr 1
    omega
  have hq0_nonneg : ∀ m, 0 ≤ geomCoeff (g 0) m :=
    geomCoeff_nonneg fun m hm ↦ le_trans (by positivity) (pow_le_of_hcond hcond 0 hm)
  have hq0_prod : geomCoeff (g 0) (n - 1) * geomCoeff (g 0) (n + 1) < (9 / 8 : ℝ) ^ d := by
    calc geomCoeff (g 0) (n - 1) * geomCoeff (g 0) (n + 1)
        ≤ r ^ (-((n - 1 : ℕ) : ℤ)) * r ^ (-((n + 1 : ℕ) : ℤ)) :=
          mul_le_mul (hr_bound (n - 1) (by omega)) (hr_bound (n + 1) (by omega))
            (hq0_nonneg _) (zpow_nonneg hr_pos.le _)
      _ = r ^ (-(2 * n : ℤ)) := hzpow.symm
      _ < (9 / 8 : ℝ) ^ d := hd
  set k := (n - 3) / 3
  have hn_eq : n = 3 * k + 3 := by omega
  have hk_sub1 : (n - 1 - 2) / 3 = k := by omega
  have hk_add1 : (n + 1 - 4) / 3 = k := by omega
  have hk_div : n / 3 = k + 1 := by omega
  have hprev := (geomCoeff_mod_two_bounds hcond (n := n - 1) (by omega) (by omega) d).2
  have hnext := (geomCoeff_mod_one_bounds hcond (n := n + 1) (by omega) (by omega) d).2
  have hmid := (geomCoeff_mod_zero_bounds hcond (n := n) (by omega) hmod d).1
  rw [hk_sub1] at hprev
  rw [hk_add1] at hnext
  rw [hk_div] at hmid
  have hgd_nonneg : ∀ m, 0 ≤ geomCoeff (g d) m :=
    geomCoeff_nonneg fun m hm ↦ le_trans (by positivity) (pow_le_of_hcond hcond d hm)
  have hbase_pos : 0 < (8 * (3 : ℝ) ^ (2 * k)) ^ d := by positivity
  have hprod_eq : (2 * (3 : ℝ) ^ k) ^ d * (4 * (3 : ℝ) ^ k) ^ d =
      (8 * (3 : ℝ) ^ (2 * k)) ^ d := by
    rw [← mul_pow]
    congr 1
    rw [show 2 * k = k + k by omega, pow_add]
    ring
  have hsq_eq : (8 * (3 : ℝ) ^ (2 * k)) ^ d * (9 / 8 : ℝ) ^ d =
      ((3 : ℝ) ^ (d * (k + 1))) ^ 2 := by
    rw [← mul_pow, show (8 * (3 : ℝ) ^ (2 * k)) * (9 / 8 : ℝ) = ((3 : ℝ) ^ (k + 1)) ^ 2 by
      rw [show k + 1 = k + 1 from rfl, pow_add, pow_one]; ring_nf]
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [isStrictLogConcaveAt_iff]
  refine ⟨by omega, ?_⟩
  calc geomCoeff (g d) (n - 1) * geomCoeff (g d) (n + 1)
      ≤ ((2 * (3 : ℝ) ^ k) ^ d * geomCoeff (g 0) (n - 1)) *
          ((4 * (3 : ℝ) ^ k) ^ d * geomCoeff (g 0) (n + 1)) :=
        mul_le_mul hprev hnext (hgd_nonneg _) (mul_nonneg (by positivity) (hq0_nonneg _))
    _ = (8 * (3 : ℝ) ^ (2 * k)) ^ d * (geomCoeff (g 0) (n - 1) * geomCoeff (g 0) (n + 1)) := by
        rw [← hprod_eq]; ring
    _ < (8 * (3 : ℝ) ^ (2 * k)) ^ d * (9 / 8 : ℝ) ^ d :=
        mul_lt_mul_of_pos_left hq0_prod hbase_pos
    _ = ((3 : ℝ) ^ (d * (k + 1))) ^ 2 := hsq_eq
    _ ≤ geomCoeff (g d) n ^ 2 := pow_le_pow_left₀ (by positivity) hmid 2

private lemma hauptsatzneu_mod_one {g : ℕ → ℕ → ℝ}
    (hcond : ∀ d n, 1 ≤ n → 0 ≤ g d n - (n : ℝ) ^ d ∧
      g d n - (n : ℝ) ^ d ≤ (g 0 n - 1) * ((n : ℝ) - 1) ^ d)
    {r : ℝ} (hr_pos : 0 < r)
    (hr_bound : ∀ n, 1 ≤ n → geomCoeff (g 0) n ≤ r ^ (-(n : ℤ)))
    {n d : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 1) (hd : thresholdD (g 0) r n < (d : ℝ)) :
    IsStrictLogConvexAt (geomCoeff (g d)) n := by
  rw [thresholdD_of_mod_one (g 0) r hmod] at hd
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlog : Real.logb (9 / 8) (3 * r ^ (-(2 * n : ℤ)) / ((n : ℝ) + 2)) =
      Real.logb (9 / 8) 3 - 2 * (n : ℝ) * Real.logb (9 / 8) r -
        Real.logb (9 / 8) ((n : ℝ) + 2) := by
    rw [Real.logb_div (by positivity) hn2_pos.ne',
      Real.logb_mul (by norm_num) (zpow_pos hr_pos _).ne', logb_rpow_zpow_eq hr_pos]
    push_cast
    ring
  rw [← hlog, Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity),
    Real.rpow_natCast] at hd
  have hrd : r ^ (-(2 * n : ℤ)) < (9 / 8 : ℝ) ^ d * (((n : ℝ) + 2) / 3) := by
    have hmul := mul_lt_mul_of_pos_right hd hn2_pos
    rw [div_mul_cancel₀ _ hn2_pos.ne'] at hmul
    linarith
  set k := (n - 4) / 3
  have hn4 : 4 ≤ n := by omega
  have hmid := (geomCoeff_mod_one_bounds hcond (n := n) (by omega) hmod d).2
  have hprev := (geomCoeff_mod_zero_bounds hcond (n := n - 1) (by omega) (by omega) d).1
  have hnext := (geomCoeff_mod_two_bounds hcond (n := n + 1) (by omega) (by omega) d).1
  have hk_prev : (n - 1) / 3 = k + 1 := by omega
  have hk_next : (n + 1 - 2) / 3 = k + 1 := by omega
  have hcast_n1 : (((n + 1 : ℕ) : ℝ) + 1) / 3 = ((n : ℝ) + 2) / 3 := by
    push_cast
    ring
  rw [hk_prev] at hprev
  rw [hk_next, hcast_n1] at hnext
  have hq0_sq : geomCoeff (g 0) n ^ 2 ≤ r ^ (-(2 * n : ℤ)) := by
    have hq0_nonneg : 0 ≤ geomCoeff (g 0) n :=
      geomCoeff_nonneg (fun m hm ↦ le_trans (by positivity) (pow_le_of_hcond hcond 0 hm)) n
    have h1 := pow_le_pow_left₀ hq0_nonneg (hr_bound n (by omega)) 2
    have h2 : (r ^ (-(n : ℤ))) ^ 2 = r ^ (-(2 * n : ℤ)) := by
      rw [← zpow_natCast, ← zpow_mul]
      congr 1
      omega
    exact h1.trans_eq h2
  have hgd_nonneg : 0 ≤ geomCoeff (g d) n :=
    geomCoeff_nonneg (fun m hm ↦ le_trans (by positivity) (pow_le_of_hcond hcond d hm)) n
  have hsq_le : geomCoeff (g d) n ^ 2 ≤ (16 * (3 : ℝ) ^ (2 * k)) ^ d * r ^ (-(2 * n : ℤ)) := by
    calc geomCoeff (g d) n ^ 2
        ≤ ((4 * (3 : ℝ) ^ k) ^ d * geomCoeff (g 0) n) ^ 2 :=
          pow_le_pow_left₀ hgd_nonneg hmid 2
      _ = ((4 * (3 : ℝ) ^ k) ^ 2) ^ d * geomCoeff (g 0) n ^ 2 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm d 2]
      _ = (16 * (3 : ℝ) ^ (2 * k)) ^ d * geomCoeff (g 0) n ^ 2 := by
          congr 2; rw [mul_pow, ← pow_mul]; ring
      _ ≤ (16 * (3 : ℝ) ^ (2 * k)) ^ d * r ^ (-(2 * n : ℤ)) :=
          mul_le_mul_of_nonneg_left hq0_sq (by positivity)
  have hprod_ge : (18 * (3 : ℝ) ^ (2 * k)) ^ d * (((n : ℝ) + 2) / 3) ≤
      geomCoeff (g d) (n - 1) * geomCoeff (g d) (n + 1) := by
    have hfac : (3 : ℝ) ^ (d * (k + 1)) * (2 * (3 : ℝ) ^ (k + 1)) ^ d =
        (18 * (3 : ℝ) ^ (2 * k)) ^ d := by
      rw [Nat.mul_comm d (k + 1), pow_mul, ← mul_pow]
      congr 1
      rw [show 2 * k = k + k by omega, pow_add, pow_add, pow_one]
      ring
    calc (18 * (3 : ℝ) ^ (2 * k)) ^ d * (((n : ℝ) + 2) / 3)
        = (3 : ℝ) ^ (d * (k + 1)) * ((2 * (3 : ℝ) ^ (k + 1)) ^ d * (((n : ℝ) + 2) / 3)) := by
          rw [← hfac]; ring
      _ ≤ geomCoeff (g d) (n - 1) * geomCoeff (g d) (n + 1) :=
          mul_le_mul hprev hnext (by positivity) (le_trans (by positivity) hprev)
  have hscale : (16 * (3 : ℝ) ^ (2 * k)) ^ d * ((9 / 8 : ℝ) ^ d * (((n : ℝ) + 2) / 3)) =
      (18 * (3 : ℝ) ^ (2 * k)) ^ d * (((n : ℝ) + 2) / 3) := by
    rw [← mul_assoc, ← mul_pow]
    congr 2
    ring
  rw [isStrictLogConvexAt_iff]
  refine ⟨by omega, ?_⟩
  calc geomCoeff (g d) n ^ 2
      ≤ (16 * (3 : ℝ) ^ (2 * k)) ^ d * r ^ (-(2 * n : ℤ)) := hsq_le
    _ < (16 * (3 : ℝ) ^ (2 * k)) ^ d * ((9 / 8 : ℝ) ^ d * (((n : ℝ) + 2) / 3)) :=
        mul_lt_mul_of_pos_left hrd (by positivity)
    _ = (18 * (3 : ℝ) ^ (2 * k)) ^ d * (((n : ℝ) + 2) / 3) := hscale
    _ ≤ geomCoeff (g d) (n - 1) * geomCoeff (g d) (n + 1) := hprod_ge

private lemma hauptsatzneu_five {g : ℕ → ℕ → ℝ} (hpos : ∀ d n, 1 ≤ n → 0 < g d n)
    (hg1 : ∀ d, g d 1 = 1)
    (hcond : ∀ d n, 1 ≤ n → 0 ≤ g d n - (n : ℝ) ^ d ∧
      g d n - (n : ℝ) ^ d ≤ (g 0 n - 1) * ((n : ℝ) - 1) ^ d)
    {r : ℝ} {d : ℕ} (hd : thresholdD (g 0) r 5 < (d : ℝ)) :
    IsStrictLogConcaveAt (geomCoeff (g d)) 5 := by
  rw [thresholdD_five] at hd
  have hq04_pos : 0 < geomCoeff (g 0) 4 := geomCoeff_pos (hpos 0) 4
  have hq06_pos : 0 < geomCoeff (g 0) 6 := geomCoeff_pos (hpos 0) 6
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_natCast] at hd
  have hq4_le := geomCoeff_four_le_refined hg1 hcond d
  have hq6_le := geomCoeff_mod_zero_le_refined hg1 hcond (n := 6) (by decide) (by decide) d
  have hq5_ge := (geomCoeff_mod_two_bounds hcond (n := 5) (by decide) (by decide) d).1
  norm_num at hq6_le hq5_ge
  rw [Nat.mul_comm d 2, pow_mul] at hq6_le
  norm_num at hq6_le
  have hq04_ge1 : (1 : ℝ) ≤ geomCoeff (g 0) 4 := by
    have h8 := two_pow_sub_one_le_geomCoeff (g := g 0) (fun m hm ↦ one_le_g_zero hcond hm)
      (n := 4) (by decide)
    linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (4 - 1) by norm_num]
  have hq06_ge1 : (1 : ℝ) ≤ geomCoeff (g 0) 6 := by
    have h32 := two_pow_sub_one_le_geomCoeff (g := g 0) (fun m hm ↦ one_le_g_zero hcond hm)
      (n := 6) (by decide)
    linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (6 - 1) by norm_num]
  have h27 : (27 : ℝ) ^ d ≤ (32 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
  have h24 : (24 : ℝ) ^ d ≤ (32 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
  have ht1 : 2 * (32 : ℝ) ^ d * geomCoeff (g 0) 6 ≤
      2 * (32 : ℝ) ^ d * geomCoeff (g 0) 4 * geomCoeff (g 0) 6 := by
    nlinarith [show (0 : ℝ) ≤ (32 : ℝ) ^ d * geomCoeff (g 0) 6 by positivity]
  have ht2 : (27 : ℝ) ^ d * geomCoeff (g 0) 4 ≤
      (32 : ℝ) ^ d * geomCoeff (g 0) 4 * geomCoeff (g 0) 6 := by
    calc (27 : ℝ) ^ d * geomCoeff (g 0) 4
        ≤ (32 : ℝ) ^ d * geomCoeff (g 0) 4 :=
          mul_le_mul_of_nonneg_right h27 hq04_pos.le
      _ ≤ (32 : ℝ) ^ d * geomCoeff (g 0) 4 * geomCoeff (g 0) 6 :=
          le_mul_of_one_le_right (by positivity) hq06_ge1
  have ht3 : (24 : ℝ) ^ d * (geomCoeff (g 0) 4 * geomCoeff (g 0) 6) ≤
      (32 : ℝ) ^ d * geomCoeff (g 0) 4 * geomCoeff (g 0) 6 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h24 hq04_pos.le) hq06_pos.le
  have h6_nonneg : 0 ≤ geomCoeff (g d) 6 :=
    geomCoeff_nonneg (fun m hm ↦ le_trans (by positivity) (pow_le_of_hcond hcond d hm)) 6
  have hexpand : (2 * (4 : ℝ) ^ d + (3 : ℝ) ^ d * geomCoeff (g 0) 4) *
        ((9 : ℝ) ^ d + (8 : ℝ) ^ d * geomCoeff (g 0) 6) =
      2 * (36 : ℝ) ^ d + 2 * (32 : ℝ) ^ d * geomCoeff (g 0) 6 +
        (27 : ℝ) ^ d * geomCoeff (g 0) 4 +
        (24 : ℝ) ^ d * (geomCoeff (g 0) 4 * geomCoeff (g 0) 6) := by
    have h49 : (4 : ℝ) ^ d * (9 : ℝ) ^ d = (36 : ℝ) ^ d := by rw [← mul_pow]; norm_num
    have h48 : (4 : ℝ) ^ d * (8 : ℝ) ^ d = (32 : ℝ) ^ d := by rw [← mul_pow]; norm_num
    have h39 : (3 : ℝ) ^ d * (9 : ℝ) ^ d = (27 : ℝ) ^ d := by rw [← mul_pow]; norm_num
    have h38 : (3 : ℝ) ^ d * (8 : ℝ) ^ d = (24 : ℝ) ^ d := by rw [← mul_pow]; norm_num
    calc (2 * (4 : ℝ) ^ d + (3 : ℝ) ^ d * geomCoeff (g 0) 4) *
          ((9 : ℝ) ^ d + (8 : ℝ) ^ d * geomCoeff (g 0) 6)
        = 2 * ((4 : ℝ) ^ d * (9 : ℝ) ^ d) + 2 * ((4 : ℝ) ^ d * (8 : ℝ) ^ d) * geomCoeff (g 0) 6 +
            ((3 : ℝ) ^ d * (9 : ℝ) ^ d) * geomCoeff (g 0) 4 +
            ((3 : ℝ) ^ d * (8 : ℝ) ^ d) * (geomCoeff (g 0) 4 * geomCoeff (g 0) 6) := by ring
      _ = 2 * (36 : ℝ) ^ d + 2 * (32 : ℝ) ^ d * geomCoeff (g 0) 6 +
            (27 : ℝ) ^ d * geomCoeff (g 0) 4 +
            (24 : ℝ) ^ d * (geomCoeff (g 0) 4 * geomCoeff (g 0) 6) := by
          rw [h49, h48, h39, h38]
  have hlt_36 : 4 * (32 : ℝ) ^ d * geomCoeff (g 0) 4 * geomCoeff (g 0) 6 < 2 * (36 : ℝ) ^ d := by
    have h32_pos : 0 < 2 * (32 : ℝ) ^ d := by positivity
    have hm := mul_lt_mul_of_pos_left hd h32_pos
    have h32_98 : 2 * (32 : ℝ) ^ d * (9 / 8 : ℝ) ^ d = 2 * (36 : ℝ) ^ d := by
      rw [mul_assoc, ← mul_pow]
      norm_num
    linarith [hm, h32_98]
  rw [isStrictLogConcaveAt_iff]
  refine ⟨by decide, ?_⟩
  calc geomCoeff (g d) 4 * geomCoeff (g d) 6
      ≤ (2 * (4 : ℝ) ^ d + (3 : ℝ) ^ d * geomCoeff (g 0) 4) *
          ((9 : ℝ) ^ d + (8 : ℝ) ^ d * geomCoeff (g 0) 6) :=
        mul_le_mul hq4_le hq6_le h6_nonneg (by positivity)
    _ ≤ 2 * (36 : ℝ) ^ d + 4 * (32 : ℝ) ^ d * geomCoeff (g 0) 4 * geomCoeff (g 0) 6 := by
        linarith [hexpand, ht1, ht2, ht3]
    _ < 4 * (36 : ℝ) ^ d := by linarith
    _ ≤ geomCoeff (g d) 5 ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hq5_ge 2
        calc (4 : ℝ) * (36 : ℝ) ^ d = ((6 : ℝ) ^ d * 2) ^ 2 := by
              rw [mul_pow, ← pow_mul, Nat.mul_comm d 2, pow_mul]
              norm_num
              ring
          _ ≤ geomCoeff (g d) 5 ^ 2 := hsq

private lemma hauptsatzneu_mod_two_ne_five {g : ℕ → ℕ → ℝ} (hg1 : ∀ d, g d 1 = 1)
    (hcond : ∀ d n, 1 ≤ n → 0 ≤ g d n - (n : ℝ) ^ d ∧
      g d n - (n : ℝ) ^ d ≤ (g 0 n - 1) * ((n : ℝ) - 1) ^ d)
    {r : ℝ} (hr_pos : 0 < r)
    (hr_bound : ∀ n, 1 ≤ n → geomCoeff (g 0) n ≤ r ^ (-(n : ℤ)))
    {n d : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 2) (h5 : n ≠ 5)
    (hd : thresholdD (g 0) r n < (d : ℝ)) :
    IsStrictLogConcaveAt (geomCoeff (g d)) n := by
  have hn8 : 8 ≤ n := by omega
  rw [thresholdD_of_mod_two_ne_five (g 0) r hmod h5] at hd
  have hlog : Real.logb (9 / 8) (2 * r ^ (-((n + 1 : ℕ) : ℤ))) =
      Real.logb (9 / 8) 2 - ((n : ℝ) + 1) * Real.logb (9 / 8) r := by
    rw [Real.logb_mul (by norm_num) (zpow_pos hr_pos _).ne', logb_rpow_zpow_eq hr_pos]
    push_cast
    ring
  rw [← hlog, Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity),
    Real.rpow_natCast] at hd
  have h89_98 : (8 / 9 : ℝ) ^ d * (9 / 8 : ℝ) ^ d = 1 := by
    rw [← mul_pow]
    norm_num
  have h89_next : (8 / 9 : ℝ) ^ d * r ^ (-((n + 1 : ℕ) : ℤ)) < 1 / 2 := by
    have hm := mul_lt_mul_of_pos_left hd (by positivity : 0 < (8 / 9 : ℝ) ^ d)
    rw [← mul_assoc, mul_comm ((8 / 9 : ℝ) ^ d) 2, mul_assoc, h89_98] at hm
    linarith
  have hr2 := r_sq_le_half hg1 hcond hr_pos hr_bound
  have h89_prev : (8 / 9 : ℝ) ^ d * r ^ (-((n - 1 : ℕ) : ℤ)) < 4 / 9 := by
    have hsplit : r ^ (-((n - 1 : ℕ) : ℤ)) = r ^ (-((n + 1 : ℕ) : ℤ)) * r ^ 2 := by
      rw [← zpow_natCast r 2, ← zpow_add₀ hr_pos.ne']
      congr 1
      omega
    have hlt_half : (8 / 9 : ℝ) ^ d * r ^ (-((n - 1 : ℕ) : ℤ)) < (1 / 2) * (1 / 2) := by
      rw [hsplit, ← mul_assoc]
      calc (8 / 9 : ℝ) ^ d * r ^ (-((n + 1 : ℕ) : ℤ)) * r ^ 2
          ≤ (8 / 9 : ℝ) ^ d * r ^ (-((n + 1 : ℕ) : ℤ)) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hr2 (by positivity)
        _ < (1 / 2) * (1 / 2) := mul_lt_mul_of_pos_right h89_next (by norm_num)
    linarith
  set k := (n - 5) / 3
  have hk_pos : 1 ≤ k := by omega
  have hk_mid : (n - 2) / 3 = k + 1 := by omega
  have hk_next : (n + 1) / 3 = k + 2 := by omega
  have hprev_bound :
      geomCoeff (g d) (n - 1) <
        (4 * (3 : ℝ) ^ k) ^ d * (((n : ℝ) - 2) * ((n : ℝ) + 7) / 18 + 4 / 9) := by
    have hq0_prev : geomCoeff (g 0) (n - 1) ≤ r ^ (-((n - 1 : ℕ) : ℤ)) :=
      hr_bound (n - 1) (by omega)
    have hbase_pos : 0 < (4 * (3 : ℝ) ^ k) ^ d := by positivity
    rcases eq_or_lt_of_le hn8 with rfl | hn11
    · have hk1 : k = 1 := by omega
      have h7 := geomCoeff_seven_le_refined hg1 hcond d
      have h56 : (5 / 6 : ℝ) ^ d ≤ (8 / 9 : ℝ) ^ d :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) d
      have h49_lt : (5 / 6 : ℝ) ^ d * geomCoeff (g 0) (8 - 1) < 4 / 9 := by
        calc (5 / 6 : ℝ) ^ d * geomCoeff (g 0) (8 - 1)
            ≤ (8 / 9 : ℝ) ^ d * geomCoeff (g 0) (8 - 1) :=
              mul_le_mul_of_nonneg_right h56
                (geomCoeff_nonneg (fun m hm ↦ le_trans (by positivity)
                  (pow_le_of_hcond hcond 0 hm)) _)
          _ ≤ (8 / 9 : ℝ) ^ d * r ^ (-((8 - 1 : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_left hq0_prev (by positivity)
          _ < 4 / 9 := h89_prev
      rw [hk1]
      norm_num at h7 ⊢
      rw [show (10 : ℝ) ^ d = (12 : ℝ) ^ d * (5 / 6 : ℝ) ^ d by rw [← mul_pow]; norm_num] at h7
      nlinarith [show (0 : ℝ) < (12 : ℝ) ^ d by positivity]
    · have hn_ge11 : 11 ≤ n := by omega
      have h10 := geomCoeff_mod_one_ge_ten_le_refined hg1 hcond
        (n := n - 1) (by omega) (by omega) d
      have hk_p1 : (n - 1 - 4) / 3 = k := by omega
      have hk_p2 : (n - 1 - 10) / 3 = k - 2 := by omega
      have hk2_eq : k = (k - 2) + 2 := by omega
      have hcast_n : (((n - 1 : ℕ) : ℝ) - 1) * (((n - 1 : ℕ) : ℝ) + 8) / 18 =
          ((n : ℝ) - 2) * ((n : ℝ) + 7) / 18 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        ring
      have h32_eq : (32 * (3 : ℝ) ^ (k - 2)) ^ d = (4 * (3 : ℝ) ^ k) ^ d * (8 / 9 : ℝ) ^ d := by
        rw [← mul_pow]
        congr 1
        conv_rhs => rw [hk2_eq, pow_add]
        norm_num
        ring
      rw [hk_p1, hk_p2, hcast_n, h32_eq] at h10
      have h89_lt : (8 / 9 : ℝ) ^ d * geomCoeff (g 0) (n - 1) < 4 / 9 := by
        calc (8 / 9 : ℝ) ^ d * geomCoeff (g 0) (n - 1)
            ≤ (8 / 9 : ℝ) ^ d * r ^ (-((n - 1 : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_left hq0_prev (by positivity)
          _ < 4 / 9 := h89_prev
      nlinarith
  have hnext_bound : geomCoeff (g d) (n + 1) < ((3 : ℝ) ^ (k + 2)) ^ d * (3 / 2) := by
    have href := geomCoeff_mod_zero_le_refined hg1 hcond (n := n + 1) (by omega) (by omega) d
    have hk_n6 : (n + 1 - 6) / 3 = k := by omega
    rw [hk_next, hk_n6] at href
    have hpow_main : (3 : ℝ) ^ (d * (k + 2)) = ((3 : ℝ) ^ (k + 2)) ^ d := by
      rw [Nat.mul_comm d (k + 2), pow_mul]
    have hpow_err : (8 * (3 : ℝ) ^ k) ^ d = ((3 : ℝ) ^ (k + 2)) ^ d * (8 / 9 : ℝ) ^ d := by
      rw [← mul_pow]
      congr 1
      rw [pow_add]
      norm_num
      ring
    rw [hpow_main, hpow_err] at href
    have hq0_next : geomCoeff (g 0) (n + 1) ≤ r ^ (-((n + 1 : ℕ) : ℤ)) :=
      hr_bound (n + 1) (by omega)
    have h89_lt : (8 / 9 : ℝ) ^ d * geomCoeff (g 0) (n + 1) < 1 / 2 :=
      (mul_le_mul_of_nonneg_left hq0_next (by positivity)).trans_lt h89_next
    have hbase_pos : 0 < ((3 : ℝ) ^ (k + 2)) ^ d := by positivity
    nlinarith
  have hmid_bound := (geomCoeff_mod_two_bounds hcond (n := n) (by omega) hmod d).1
  rw [hk_mid] at hmid_bound
  have hprev_nonneg : 0 ≤ geomCoeff (g d) (n - 1) :=
    geomCoeff_nonneg (fun m hm ↦ le_trans (by positivity) (pow_le_of_hcond hcond d hm)) (n - 1)
  have hnext_pos : 0 < geomCoeff (g d) (n + 1) := by
    have h1 := (geomCoeff_mod_zero_bounds hcond (n := n + 1) (by omega) (by omega) d).1
    linarith [show (0 : ℝ) < (3 : ℝ) ^ (d * ((n + 1) / 3)) by positivity]
  have hquad : (((n : ℝ) - 2) * ((n : ℝ) + 7) / 18 + 4 / 9) * (3 / 2) <
      (((n : ℝ) + 1) / 3) ^ 2 := by
    have hdiff : (((n : ℝ) + 1) / 3) ^ 2 -
        (((n : ℝ) - 2) * ((n : ℝ) + 7) / 18 + 4 / 9) * (3 / 2) =
        ((2 * (n : ℝ) - 7) ^ 2 + 39) / 144 := by ring
    have hpos_diff : 0 < ((2 * (n : ℝ) - 7) ^ 2 + 39) / 144 := by positivity
    linarith
  have hscale_eq : (4 * (3 : ℝ) ^ k) ^ d * ((3 : ℝ) ^ (k + 2)) ^ d =
      ((2 * (3 : ℝ) ^ (k + 1)) ^ d) ^ 2 := by
    have hbase : (4 * (3 : ℝ) ^ k) * (3 : ℝ) ^ (k + 2) = (2 * (3 : ℝ) ^ (k + 1)) ^ 2 := by
      rw [show k + 2 = k + 1 + 1 by omega, pow_succ, pow_succ]
      ring
    rw [← mul_pow, hbase, ← pow_mul, ← pow_mul, Nat.mul_comm 2 d]
  have hscale_pos : 0 < ((2 * (3 : ℝ) ^ (k + 1)) ^ d) ^ 2 := by positivity
  rw [isStrictLogConcaveAt_iff]
  refine ⟨by omega, ?_⟩
  calc geomCoeff (g d) (n - 1) * geomCoeff (g d) (n + 1)
      < ((4 * (3 : ℝ) ^ k) ^ d * (((n : ℝ) - 2) * ((n : ℝ) + 7) / 18 + 4 / 9)) *
          (((3 : ℝ) ^ (k + 2)) ^ d * (3 / 2)) :=
        mul_lt_mul'' hprev_bound hnext_bound hprev_nonneg hnext_pos.le
    _ = ((2 * (3 : ℝ) ^ (k + 1)) ^ d) ^ 2 *
          ((((n : ℝ) - 2) * ((n : ℝ) + 7) / 18 + 4 / 9) * (3 / 2)) := by
        rw [← hscale_eq]; ring
    _ < ((2 * (3 : ℝ) ^ (k + 1)) ^ d) ^ 2 * (((n : ℝ) + 1) / 3) ^ 2 :=
        mul_lt_mul_of_pos_left hquad hscale_pos
    _ = ((2 * (3 : ℝ) ^ (k + 1)) ^ d * (((n : ℝ) + 1) / 3)) ^ 2 := by ring
    _ ≤ geomCoeff (g d) n ^ 2 := pow_le_pow_left₀ (by positivity) hmid_bound 2

/-! ### 2. Main Log-Concavity Dichotomy Theorem -/

/-- For $n \ge 3$, $d > D^g(n)$, and $n \not\equiv 1 \pmod 3$, the geometric generating sequence
$q^{g_d}$ is strictly log-concave at $n$. The condition $r \le 1$ from Theorem 1.1 follows
automatically ($r < 1$) from `hr_pos`, `hg1`, `hcond`, and `hr_bound` via $r^2 \le 1 / 2$. -/
theorem hauptsatzneu_isStrictLogConcaveAt_of_mod_ne_one {g : ℕ → ℕ → ℝ}
    (hpos : ∀ d n, 1 ≤ n → 0 < g d n) (hg1 : ∀ d, g d 1 = 1)
    (hcond : ∀ d n, 1 ≤ n → 0 ≤ g d n - (n : ℝ) ^ d ∧
      g d n - (n : ℝ) ^ d ≤ (g 0 n - 1) * ((n : ℝ) - 1) ^ d)
    {r : ℝ} (hr_pos : 0 < r)
    (hr_bound : ∀ n, 1 ≤ n → geomCoeff (g 0) n ≤ r ^ (-(n : ℤ)))
    {n d : ℕ} (hn : 3 ≤ n) (hd : thresholdD (g 0) r n < (d : ℝ)) (hmod : n % 3 ≠ 1) :
    IsStrictLogConcaveAt (geomCoeff (g d)) n := by
  have hmod3 : n % 3 = 0 ∨ n % 3 = 2 := by omega
  rcases hmod3 with h0 | h2
  · exact hauptsatzneu_mod_zero hcond hr_pos hr_bound hn h0 hd
  · by_cases h5 : n = 5
    · subst h5
      exact hauptsatzneu_five hpos hg1 hcond hd
    · exact hauptsatzneu_mod_two_ne_five hg1 hcond hr_pos hr_bound hn h2 h5 hd

/-- Characterization of log-concavity failure in ratio form for $n \ge 3$ and $d > D^g(n)$:
the ratio $(q^{g_d}(n))^2 / (q^{g_d}(n - 1) q^{g_d}(n + 1)) < 1$ holds if and only if
$n \equiv 1 \pmod 3$. The condition $r \le 1$ from Theorem 1.1 follows automatically ($r < 1$)
from `hr_pos`, `hg1`, `hcond`, and `hr_bound` via $r^2 \le 1 / 2$. -/
theorem hauptsatzneu_div_lt_one_iff {g : ℕ → ℕ → ℝ}
    (hpos : ∀ d n, 1 ≤ n → 0 < g d n) (hg1 : ∀ d, g d 1 = 1)
    (hcond : ∀ d n, 1 ≤ n → 0 ≤ g d n - (n : ℝ) ^ d ∧
      g d n - (n : ℝ) ^ d ≤ (g 0 n - 1) * ((n : ℝ) - 1) ^ d)
    {r : ℝ} (hr_pos : 0 < r)
    (hr_bound : ∀ n, 1 ≤ n → geomCoeff (g 0) n ≤ r ^ (-(n : ℤ)))
    {n d : ℕ} (hn : 3 ≤ n) (hd : thresholdD (g 0) r n < (d : ℝ)) :
    geomCoeff (g d) n ^ 2 / (geomCoeff (g d) (n - 1) * geomCoeff (g d) (n + 1)) < 1 ↔
      n % 3 = 1 := by
  have hprod_pos : 0 < geomCoeff (g d) (n - 1) * geomCoeff (g d) (n + 1) :=
    mul_pos (geomCoeff_pos (hpos d) (n - 1)) (geomCoeff_pos (hpos d) (n + 1))
  rw [div_lt_one_iff_isStrictLogConvexAt (by omega) hprod_pos]
  constructor
  · intro hconv
    by_contra hne
    exact (hauptsatzneu_isStrictLogConcaveAt_of_mod_ne_one hpos hg1 hcond hr_pos
      hr_bound hn hd hne).isLogConcaveAt.not_isStrictLogConvexAt hconv
  · intro h1
    exact hauptsatzneu_mod_one hcond hr_pos hr_bound hn h1 hd

/-- Exception-set characterization for $n \ge 3$ and $d > D^g(n)$: $n \in E^{q^{g_d}}$ if and
only if $n \equiv 1 \pmod 3$. The condition $r \le 1$ from Theorem 1.1 follows automatically
($r < 1$) from `hr_pos`, `hg1`, `hcond`, and `hr_bound` via $r^2 \le 1 / 2$. -/
theorem hauptsatzneu_mem_exceptionSet_iff {g : ℕ → ℕ → ℝ}
    (hpos : ∀ d n, 1 ≤ n → 0 < g d n) (hg1 : ∀ d, g d 1 = 1)
    (hcond : ∀ d n, 1 ≤ n → 0 ≤ g d n - (n : ℝ) ^ d ∧
      g d n - (n : ℝ) ^ d ≤ (g 0 n - 1) * ((n : ℝ) - 1) ^ d)
    {r : ℝ} (hr_pos : 0 < r)
    (hr_bound : ∀ n, 1 ≤ n → geomCoeff (g 0) n ≤ r ^ (-(n : ℤ)))
    {n d : ℕ} (hn : 3 ≤ n) (hd : thresholdD (g 0) r n < (d : ℝ)) :
    n ∈ exceptionSet (geomCoeff (g d)) ↔ n % 3 = 1 := by
  have hprod_pos : 0 < geomCoeff (g d) (n - 1) * geomCoeff (g d) (n + 1) :=
    mul_pos (geomCoeff_pos (hpos d) (n - 1)) (geomCoeff_pos (hpos d) (n + 1))
  rw [mem_exceptionSet_iff, ← div_lt_one_iff_isStrictLogConvexAt (by omega) hprod_pos]
  exact hauptsatzneu_div_lt_one_iff hpos hg1 hcond hr_pos hr_bound hn hd

/-- Log-concavity characterization for $n \ge 3$ and $d > D^g(n)$: $q^{g_d}$ is log-concave at
$n$ if and only if $n \not\equiv 1 \pmod 3$. The condition $r \le 1$ from Theorem 1.1 follows
automatically ($r < 1$) from `hr_pos`, `hg1`, `hcond`, and `hr_bound` via $r^2 \le 1 / 2$. -/
theorem hauptsatzneu_isLogConcaveAt_iff {g : ℕ → ℕ → ℝ}
    (hpos : ∀ d n, 1 ≤ n → 0 < g d n) (hg1 : ∀ d, g d 1 = 1)
    (hcond : ∀ d n, 1 ≤ n → 0 ≤ g d n - (n : ℝ) ^ d ∧
      g d n - (n : ℝ) ^ d ≤ (g 0 n - 1) * ((n : ℝ) - 1) ^ d)
    {r : ℝ} (hr_pos : 0 < r)
    (hr_bound : ∀ n, 1 ≤ n → geomCoeff (g 0) n ≤ r ^ (-(n : ℤ)))
    {n d : ℕ} (hn : 3 ≤ n) (hd : thresholdD (g 0) r n < (d : ℝ)) :
    IsLogConcaveAt (geomCoeff (g d)) n ↔ n % 3 ≠ 1 := by
  rw [isLogConcaveAt_iff_not_isStrictLogConvexAt (by omega), ← mem_exceptionSet_iff,
    hauptsatzneu_mem_exceptionSet_iff hpos hg1 hcond hr_pos hr_bound hn hd]

end Papers.arxiv_2302_13327
