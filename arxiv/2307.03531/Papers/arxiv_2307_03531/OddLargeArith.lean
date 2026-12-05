module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "A Note On The Cross-Sperner
   Families", arXiv:2307.03531, https://arxiv.org/abs/2307.03531. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Range

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Arithmetic Inequalities for the Odd Large-Intersection Case

This module proves the self-contained rational and natural-number inequalities used to rule out
large cross-intersection configurations in the odd case $n = 2d + 1$:

* `oddLarge_subpart1_rat`: the analytic tail bound for $d \ge 9$, $m \ge 4$, $m + 5 \le d$, and
  $2^m \le s < 2^{m+1}$.
* `oddLarge_d_ge8_rat`: the two-level colex-weight box pruning inequality for all $d \ge 8$,
  using a $k = 5$ grid reduction followed by a $k = 7$ refinement on the four surviving boxes.
* `oddLarge_d7_rat`: the $d = 7$ colex-weight inequality with $16 \le c$, using the $k = 5$ grid
  reduction followed by exact integer verification over the five surviving boxes.

## Main declarations

* `Papers.arxiv_2307_03531.bc`: binary popcount helper on `ℕ`.
* `Papers.arxiv_2307_03531.weight73`: rational colex weight $\sum_{k < q} (7/3)^{\mathrm{bc}(k)}$.
* `Papers.arxiv_2307_03531.oddLarge_subpart1_rat`: tail bound for $d \ge 9$ and $m + 5 \le d$.
* `Papers.arxiv_2307_03531.oddLarge_d_ge8_rat`: rational box bound for $d \ge 8$.
* `Papers.arxiv_2307_03531.oddLarge_d7_rat`: rational bound for $d = 7$ and $16 \le c$.

## Source correspondence

* Section 2, Lemma 2.4 (`main.tex`, lines 200–207): arithmetic estimates
  supporting the odd-$n$ case when the common intersections do not partition the ground set.
-/

public section

open Finset

namespace Papers.arxiv_2307_03531

section ColexHelpers

/-- Binary popcount (number of `1`-bits in the binary expansion of a natural number). -/
def bc : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + bc ((n + 1) / 2)

@[simp]
theorem bc_zero : bc 0 = 0 := by rw [bc]

@[simp]
theorem bc_succ (n : ℕ) : bc (n + 1) = (n + 1) % 2 + bc ((n + 1) / 2) := by rw [bc]

private theorem bc_le_of_lt_pow_two : ∀ {n i : ℕ}, i < 2 ^ n → bc i ≤ n := by
  intro n
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    simp
  | succ n ih =>
    intro i hi
    cases i with
    | zero => simp
    | succ j =>
      have hdiv : (j + 1) / 2 < 2 ^ n := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        simpa [pow_succ] using hi
      have h1 : bc ((j + 1) / 2) ≤ n := ih hdiv
      have h2 : (j + 1) % 2 ≤ 1 := by omega
      rw [bc_succ]
      omega

/-- Rational colex weight $\sum_{k < q} (7/3)^{\mathrm{bc}(k)}$. -/
def weight73 (q : ℕ) : ℚ :=
  ∑ k ∈ Finset.range q, (7 / 3 : ℚ) ^ bc k

theorem weight73_def :
    weight73 = fun q ↦ ∑ k ∈ Finset.range q, (7 / 3 : ℚ) ^ bc k := by
  rfl

@[simp]
theorem weight73_apply (q : ℕ) :
    weight73 q = ∑ k ∈ Finset.range q, (7 / 3 : ℚ) ^ bc k := by
  rfl

private def colexNum73 (Kpow q : ℕ) : ℕ :=
  ∑ k ∈ Finset.range q, 7 ^ bc k * 3 ^ (Kpow - bc k)

private theorem mul_weight73_eq_colexNum73 {Kpow q : ℕ} (hq : ∀ k < q, bc k ≤ Kpow) :
    (3 : ℚ) ^ Kpow * weight73 q = (colexNum73 Kpow q : ℚ) := by
  rw [weight73_apply, colexNum73, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsub : Kpow = bc k + (Kpow - bc k) :=
    (Nat.add_sub_of_le (hq k (Finset.mem_range.mp hk))).symm
  push_cast
  conv_lhs => rw [hsub, pow_add]
  field_simp
  rw [← mul_pow]
  norm_num

private def bcFast : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n % 2 + bcFast fuel (n / 2)

private theorem bcFast_eq : ∀ {fuel n : ℕ}, n < 2 ^ fuel → bcFast fuel n = bc n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by omega
    simp [bcFast]
  | succ fuel ih =>
    intro n hn
    cases n with
    | zero => simp [bcFast]
    | succ m =>
      have hdiv : (m + 1) / 2 < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        simpa [pow_succ] using hn
      simp only [bcFast, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [ih hdiv, bc_succ]

private inductive SegTree
  | leaf (val : ℕ)
  | node (sum : ℕ) (left right : SegTree)

private def segSum : SegTree → ℕ
  | .leaf v => v
  | .node s _ _ => s

private def buildSegTree (Kpow fuel : ℕ) : ℕ → ℕ → SegTree
  | 0, k => .leaf (7 ^ bcFast fuel k * 3 ^ (Kpow - bcFast fuel k))
  | d + 1, k =>
    let l := buildSegTree Kpow fuel d k
    let r := buildSegTree Kpow fuel d (k + 2 ^ d)
    .node (segSum l + segSum r) l r

private def treePrefix : ℕ → SegTree → ℕ → ℕ
  | 0, .leaf v, q => if q == 0 then 0 else v
  | d + 1, .node s l r, q =>
    if 2 ^ (d + 1) ≤ q then s
    else if q ≤ 2 ^ d then treePrefix d l q
    else segSum l + treePrefix d r (q - 2 ^ d)
  | _, _, _ => 0

private def colexSeg (Kpow k n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, 7 ^ bc (k + i) * 3 ^ (Kpow - bc (k + i))

private theorem colexSeg_add (Kpow k a b : ℕ) :
    colexSeg Kpow k (a + b) = colexSeg Kpow k a + colexSeg Kpow (k + a) b := by
  simp only [colexSeg, Finset.sum_range_add, add_assoc]

private theorem buildSegTree_spec (Kpow fuel : ℕ) :
    ∀ d k, k + 2 ^ d ≤ 2 ^ fuel →
      segSum (buildSegTree Kpow fuel d k) = colexSeg Kpow k (2 ^ d) ∧
        ∀ q ≤ 2 ^ d, treePrefix d (buildSegTree Kpow fuel d k) q = colexSeg Kpow k q := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hbc : bcFast fuel k = bc k := bcFast_eq (by omega)
    refine ⟨by simp [buildSegTree, segSum, colexSeg, hbc], fun q hq ↦ ?_⟩
    obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    · simp [buildSegTree, treePrefix, colexSeg]
    · simp [buildSegTree, treePrefix, colexSeg, hbc]
  | succ d ih =>
    intro k hk
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    rw [hpow] at hk
    have hk1 : k + 2 ^ d ≤ 2 ^ fuel :=
      le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hk
    have hk2 : k + 2 ^ d + 2 ^ d ≤ 2 ^ fuel := by rw [add_assoc]; exact hk
    obtain ⟨hL1, hL2⟩ := ih k hk1
    obtain ⟨hR1, hR2⟩ := ih (k + 2 ^ d) hk2
    refine ⟨?_, fun q hq ↦ ?_⟩
    · dsimp only [buildSegTree]
      change segSum (buildSegTree Kpow fuel d k) +
          segSum (buildSegTree Kpow fuel d (k + 2 ^ d)) = colexSeg Kpow k (2 ^ (d + 1))
      rw [hL1, hR1, hpow, colexSeg_add]
    · dsimp only [buildSegTree, treePrefix]
      split_ifs with hfull hleft
      · obtain rfl : q = 2 ^ (d + 1) := by omega
        rw [hL1, hR1, hpow, colexSeg_add]
      · exact hL2 q hleft
      · rw [hL1, hR2 (q - 2 ^ d) (by omega), ← colexSeg_add]
        congr 1
        omega

private def seg6 : SegTree := buildSegTree 6 6 6 0
private def seg8 : SegTree := buildSegTree 8 8 8 0

private theorem treePrefix_seg6 {q : ℕ} (hq : q ≤ 64) :
    treePrefix 6 seg6 q = colexNum73 6 q := by
  simpa [seg6, colexSeg, colexNum73] using (buildSegTree_spec 6 6 6 0 (by decide)).2 q hq

private theorem treePrefix_seg8 {q : ℕ} (hq : q ≤ 256) :
    treePrefix 8 seg8 q = colexNum73 8 q := by
  simpa [seg8, colexSeg, colexNum73] using (buildSegTree_spec 8 8 8 0 (by decide)).2 q hq

private def sqrtSearch (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi + 1) / 2
    if mid * mid ≤ n then sqrtSearch n fuel mid hi else sqrtSearch n fuel lo (mid - 1)

private def sqrtFast (n : ℕ) : ℕ := sqrtSearch n 10 0 512

private theorem sqrtSearch_sq (n : ℕ) :
    ∀ fuel lo hi, lo * lo ≤ n → (sqrtSearch n fuel lo hi) ^ 2 ≤ n := by
  intro fuel
  induction fuel with
  | zero => intro lo hi hlo; simpa [sqrtSearch, sq] using hlo
  | succ fuel ih =>
    intro lo hi hlo
    dsimp [sqrtSearch]
    split_ifs with hmid
    · exact ih _ hi hmid
    · exact ih lo _ hlo

private theorem sqrtFast_sq (n : ℕ) : (sqrtFast n) ^ 2 ≤ n :=
  sqrtSearch_sq n 10 0 512 (by omega)

private def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, p => p lo
  | d + 1, lo, p => allPow2 d lo p && allPow2 d (lo + 2 ^ d) p

private theorem allPow2_spec :
    ∀ d lo p, allPow2 d lo p = true → ∀ x, lo ≤ x → x < lo + 2 ^ d → p x = true := by
  intro d
  induction d with
  | zero =>
    intro lo p h x hx1 hx2
    obtain rfl : x = lo := by omega
    exact h
  | succ d ih =>
    intro lo p h x hx1 hx2
    simp only [allPow2, Bool.and_eq_true] at h
    by_cases hlt : x < lo + 2 ^ d
    · exact ih lo p h.1 x hx1 hlt
    · have hpow : lo + 2 ^ (d + 1) = (lo + 2 ^ d) + 2 ^ d := by rw [pow_succ]; omega
      exact ih (lo + 2 ^ d) p h.2 x (by omega) (by omega)

end ColexHelpers

section Subpart1

/-- Analytic tail estimate for $d \ge 9$, $m \ge 4$, $m + 5 \le d$, and $2^m \le s < 2^{m+1}$. -/
theorem oddLarge_subpart1_rat {d m s : ℕ} (_hd : 9 ≤ d) (hm4 : 4 ≤ m) (hmd : m + 5 ≤ d)
    (_hs1 : 2 ^ m ≤ s) (hs2 : s < 2 ^ (m + 1)) :
    ((10 / 3 : ℚ) ^ d + (7 / 3 : ℚ) * (10 / 3 : ℚ) ^ (m + 2)) *
      ((10 / 3 : ℚ) ^ (d + 1) - (7 / 3 : ℚ) ^ (d + 1 - m) * (10 / 3 : ℚ) ^ m) +
      (3 * (2 : ℚ) ^ d - 1) * (7 / 3 : ℚ) ^ d +
      ((s : ℚ) - 1) * (7 / 3 : ℚ) ^ (2 * d + 1) < (10 / 3 : ℚ) ^ (2 * d + 1) := by
  set k : ℕ := d - m
  have hk5 : 5 ≤ k := by omega
  have hd_eq : d = m + k := by omega
  have hd1m : d + 1 - m = k + 1 := by omega
  have h2d1_a : 2 * d + 1 = d + m + (k + 1) := by omega
  have h2d1_b : 2 * d + 1 = m + 2 + (d + 1) + (k - 2) := by omega
  have hprod_le :
      ((10 / 3 : ℚ) ^ d + (7 / 3 : ℚ) * (10 / 3 : ℚ) ^ (m + 2)) *
        ((10 / 3 : ℚ) ^ (d + 1) - (7 / 3 : ℚ) ^ (d + 1 - m) * (10 / 3 : ℚ) ^ m) ≤
        (10 / 3 : ℚ) ^ (2 * d + 1) *
          (1 - (7 / 10 : ℚ) ^ (k + 1) + (7 / 3 : ℚ) * (3 / 10 : ℚ) ^ (k - 2)) := by
    have hneg : 0 ≤ (7 / 3 : ℚ) * (10 / 3 : ℚ) ^ (m + 2) *
        ((7 / 3 : ℚ) ^ (k + 1) * (10 / 3 : ℚ) ^ m) := by positivity
    have hid1 : (10 / 3 : ℚ) ^ d * (10 / 3 : ℚ) ^ (d + 1) = (10 / 3 : ℚ) ^ (2 * d + 1) := by
      rw [← pow_add]; congr 1; omega
    have hid2 : (10 / 3 : ℚ) ^ d * ((7 / 3 : ℚ) ^ (k + 1) * (10 / 3 : ℚ) ^ m) =
        (10 / 3 : ℚ) ^ (2 * d + 1) * (7 / 10 : ℚ) ^ (k + 1) := by
      have h1 : (10 / 3 : ℚ) ^ (k + 1) * (7 / 10 : ℚ) ^ (k + 1) = (7 / 3 : ℚ) ^ (k + 1) := by
        rw [← mul_pow]; norm_num
      conv_rhs => rw [h2d1_a, pow_add, pow_add (10 / 3 : ℚ) d m]
      calc
        (10 / 3 : ℚ) ^ d * ((7 / 3 : ℚ) ^ (k + 1) * (10 / 3 : ℚ) ^ m)
            = (10 / 3 : ℚ) ^ d * (10 / 3 : ℚ) ^ m *
                ((10 / 3 : ℚ) ^ (k + 1) * (7 / 10 : ℚ) ^ (k + 1)) := by rw [h1]; ring
        _ = _ := by ring
    have hid3 : (7 / 3 : ℚ) * (10 / 3 : ℚ) ^ (m + 2) * (10 / 3 : ℚ) ^ (d + 1) =
        (10 / 3 : ℚ) ^ (2 * d + 1) * ((7 / 3 : ℚ) * (3 / 10 : ℚ) ^ (k - 2)) := by
      have h1 : (10 / 3 : ℚ) ^ (k - 2) * (3 / 10 : ℚ) ^ (k - 2) = 1 := by
        rw [← mul_pow]; norm_num
      conv_rhs => rw [h2d1_b, pow_add, pow_add (10 / 3 : ℚ) (m + 2) (d + 1)]
      calc
        (7 / 3 : ℚ) * (10 / 3 : ℚ) ^ (m + 2) * (10 / 3 : ℚ) ^ (d + 1)
            = (7 / 3 : ℚ) * ((10 / 3 : ℚ) ^ (m + 2) * (10 / 3 : ℚ) ^ (d + 1)) *
                ((10 / 3 : ℚ) ^ (k - 2) * (3 / 10 : ℚ) ^ (k - 2)) := by rw [h1]; ring
        _ = _ := by ring
    rw [hd1m]
    linarith [hid1, hid2, hid3, hneg]
  have h10_split : (10 / 3 : ℚ) ^ (2 * d + 1) = (10 / 3 : ℚ) * ((10 / 3 : ℚ) ^ 2) ^ d := by
    rw [pow_add, pow_mul]; ring
  have hlin_lt :
      (3 * (2 : ℚ) ^ d - 1) * (7 / 3 : ℚ) ^ d <
        (10 / 3 : ℚ) ^ (2 * d + 1) * ((9 / 10 : ℚ) * (21 / 50 : ℚ) ^ d) := by
    have h73pos : (0 : ℚ) < (7 / 3 : ℚ) ^ d := by positivity
    have hbase : (10 / 3 : ℚ) ^ 2 * (21 / 50 : ℚ) = 2 * (7 / 3 : ℚ) := by norm_num
    have hid : (10 / 3 : ℚ) ^ (2 * d + 1) * ((9 / 10 : ℚ) * (21 / 50 : ℚ) ^ d) =
        3 * (2 : ℚ) ^ d * (7 / 3 : ℚ) ^ d := by
      rw [h10_split]
      calc
        _ = 3 * (((10 / 3 : ℚ) ^ 2 * (21 / 50 : ℚ)) ^ d) := by rw [mul_pow]; ring
        _ = 3 * (2 : ℚ) ^ d * (7 / 3 : ℚ) ^ d := by rw [hbase, mul_pow]; ring
    linarith [hid, h73pos]
  have htail_lt :
      ((s : ℚ) - 1) * (7 / 3 : ℚ) ^ (2 * d + 1) <
        (10 / 3 : ℚ) ^ (2 * d + 1) *
          ((7 / 10 : ℚ) * (2 : ℚ) ^ (m + 1) * (49 / 100 : ℚ) ^ d) := by
    have hs_lt : (s : ℚ) < (2 : ℚ) ^ (m + 1) := by exact_mod_cast hs2
    have h73pos : (0 : ℚ) < (7 / 3 : ℚ) ^ (2 * d + 1) := by positivity
    have hbase : (10 / 3 : ℚ) ^ 2 * (49 / 100 : ℚ) = (7 / 3 : ℚ) ^ 2 := by norm_num
    have hid : (10 / 3 : ℚ) ^ (2 * d + 1) *
        ((7 / 10 : ℚ) * (2 : ℚ) ^ (m + 1) * (49 / 100 : ℚ) ^ d) =
        (2 : ℚ) ^ (m + 1) * (7 / 3 : ℚ) ^ (2 * d + 1) := by
      rw [h10_split, pow_add (7 / 3 : ℚ) (2 * d) 1, pow_mul (7 / 3 : ℚ) 2 d]
      calc
        _ = (2 : ℚ) ^ (m + 1) * ((7 / 3 : ℚ) * ((10 / 3 : ℚ) ^ 2 * (49 / 100 : ℚ)) ^ d) := by
          rw [mul_pow]; ring
        _ = _ := by rw [hbase]; ring
    nlinarith [hid, hs_lt, h73pos]
  have ht1 : (7 / 3 : ℚ) * (3 / 10 : ℚ) ^ (k - 2) < (54 / 100 : ℚ) * (7 / 10 : ℚ) ^ (k + 1) := by
    have hpow_le : (3 / 10 : ℚ) ^ (k - 5) ≤ (7 / 10 : ℚ) ^ (k - 5) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hcoeff : (7 / 3 : ℚ) * (3 / 10 : ℚ) ^ 3 < (54 / 100 : ℚ) * (7 / 10 : ℚ) ^ 6 := by
      norm_num
    have hpos : (0 : ℚ) < (7 / 10 : ℚ) ^ (k - 5) := by positivity
    rw [show k - 2 = 3 + (k - 5) by omega, show k + 1 = 6 + (k - 5) by omega, pow_add, pow_add]
    calc
      (7 / 3 : ℚ) * ((3 / 10 : ℚ) ^ 3 * (3 / 10 : ℚ) ^ (k - 5))
          = ((7 / 3 : ℚ) * (3 / 10 : ℚ) ^ 3) * (3 / 10 : ℚ) ^ (k - 5) := by ring
      _ ≤ ((7 / 3 : ℚ) * (3 / 10 : ℚ) ^ 3) * (7 / 10 : ℚ) ^ (k - 5) := by gcongr
      _ < ((54 / 100 : ℚ) * (7 / 10 : ℚ) ^ 6) * (7 / 10 : ℚ) ^ (k - 5) :=
        mul_lt_mul_of_pos_right hcoeff hpos
      _ = _ := by ring
  have ht2 : (9 / 10 : ℚ) * (21 / 50 : ℚ) ^ d < (1 / 100 : ℚ) * (7 / 10 : ℚ) ^ (k + 1) := by
    have hsplit : (21 / 50 : ℚ) ^ k = (3 / 5 : ℚ) ^ k * (7 / 10 : ℚ) ^ k := by
      rw [← mul_pow]; norm_num
    have hm_le : (21 / 50 : ℚ) ^ m ≤ (21 / 50 : ℚ) ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm4
    have hk_le : (3 / 5 : ℚ) ^ k ≤ (3 / 5 : ℚ) ^ 5 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk5
    have hcoeff : (9 / 10 : ℚ) * (21 / 50 : ℚ) ^ 4 * (3 / 5 : ℚ) ^ 5 <
        (1 / 100 : ℚ) * (7 / 10 : ℚ) := by norm_num
    have hpos : (0 : ℚ) < (7 / 10 : ℚ) ^ k := by positivity
    rw [hd_eq, pow_add, hsplit, pow_succ' (7 / 10 : ℚ) k]
    calc
      _ = ((9 / 10 : ℚ) * (21 / 50 : ℚ) ^ m * (3 / 5 : ℚ) ^ k) * (7 / 10 : ℚ) ^ k := by ring
      _ ≤ ((9 / 10 : ℚ) * (21 / 50 : ℚ) ^ 4 * (3 / 5 : ℚ) ^ 5) * (7 / 10 : ℚ) ^ k := by gcongr
      _ < _ := by nlinarith
  have ht3 :
      (7 / 10 : ℚ) * (2 : ℚ) ^ (m + 1) * (49 / 100 : ℚ) ^ d <
        (32 / 100 : ℚ) * (7 / 10 : ℚ) ^ (k + 1) := by
    have hm_le : (49 / 50 : ℚ) ^ m ≤ (49 / 50 : ℚ) ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm4
    have hk_le : (7 / 10 : ℚ) ^ k ≤ (7 / 10 : ℚ) ^ 5 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk5
    have hcoeff : 2 * (49 / 50 : ℚ) ^ 4 * (7 / 10 : ℚ) ^ 5 < (32 / 100 : ℚ) := by norm_num
    have hpos : (0 : ℚ) < (7 / 10 : ℚ) ^ (k + 1) := by positivity
    have h49k : (49 / 100 : ℚ) ^ k = (7 / 10 : ℚ) ^ k * (7 / 10 : ℚ) ^ k := by
      rw [← mul_pow]; norm_num
    have h4950m : (2 : ℚ) ^ m * (49 / 100 : ℚ) ^ m = (49 / 50 : ℚ) ^ m := by
      rw [← mul_pow]; norm_num
    have hid :
        (7 / 10 : ℚ) * (2 : ℚ) ^ (m + 1) * (49 / 100 : ℚ) ^ d =
          2 * (49 / 50 : ℚ) ^ m * (7 / 10 : ℚ) ^ k * (7 / 10 : ℚ) ^ (k + 1) := by
      conv_lhs => rw [pow_succ (2 : ℚ) m, hd_eq, pow_add, h49k]
      conv_rhs => rw [pow_succ (7 / 10 : ℚ) k]
      calc
        _ = 2 * ((2 : ℚ) ^ m * (49 / 100 : ℚ) ^ m) * (7 / 10 : ℚ) ^ k *
              ((7 / 10 : ℚ) ^ k * (7 / 10 : ℚ)) := by ring
        _ = _ := by rw [h4950m]
    rw [hid]
    calc
      2 * (49 / 50 : ℚ) ^ m * (7 / 10 : ℚ) ^ k * (7 / 10 : ℚ) ^ (k + 1)
          ≤ 2 * (49 / 50 : ℚ) ^ 4 * (7 / 10 : ℚ) ^ 5 * (7 / 10 : ℚ) ^ (k + 1) := by gcongr
      _ < _ := by nlinarith
  have hpowM : (0 : ℚ) < (10 / 3 : ℚ) ^ (2 * d + 1) := by positivity
  have h7pos : (0 : ℚ) < (7 / 10 : ℚ) ^ (k + 1) := by positivity
  have hsum_norm :
      1 - (7 / 10 : ℚ) ^ (k + 1) + (7 / 3 : ℚ) * (3 / 10 : ℚ) ^ (k - 2) +
        (9 / 10 : ℚ) * (21 / 50 : ℚ) ^ d +
        (7 / 10 : ℚ) * (2 : ℚ) ^ (m + 1) * (49 / 100 : ℚ) ^ d < 1 := by
    linarith [ht1, ht2, ht3]
  have hcomb :
      (10 / 3 : ℚ) ^ (2 * d + 1) *
        (1 - (7 / 10 : ℚ) ^ (k + 1) + (7 / 3 : ℚ) * (3 / 10 : ℚ) ^ (k - 2) +
          (9 / 10 : ℚ) * (21 / 50 : ℚ) ^ d +
          (7 / 10 : ℚ) * (2 : ℚ) ^ (m + 1) * (49 / 100 : ℚ) ^ d) <
        (10 / 3 : ℚ) ^ (2 * d + 1) := by nlinarith
  linarith [hprod_le, hlin_lt, htail_lt, hcomb]

end Subpart1

section BoxChecks

private def boxB1Ge8 (K qA qB : ℕ) : Bool :=
  decide (509 * K ^ 2 < 256 * (K + qA + 1) * (K + qB + 1))

private def boxB2Ge8 (K qA qB : ℕ) : Bool :=
  decide (509 * K ^ 2 < 256 * (2 * K - qA) * (2 * K - qB))

private def boxSumGe8 (t : SegTree) (depth k W qA qB : ℕ) : Bool :=
  let K := 2 ^ k
  let S := sqrtFast (W + (qB - qA) ^ 2)
  let cA := treePrefix depth t (K + qA + 1)
  let cB := treePrefix depth t (K + qB + 1)
  decide (
    cA * cB * (2 * K * 5 ^ 8) +
      9 * 21 ^ 8 * (3 * 2 * K * 10 ^ (2 * k + 1 - 9)) +
      (4 * K - qA - qB - S) * 7 ^ 17 * (3 * 10 ^ (2 * k + 1 - 9)) ≤
      3 * 2 * K * 10 ^ (2 * k + 1) * 5 ^ 8)

private def isSurv5Ge8 (qA qB : ℕ) : Bool :=
  (qA == 14 && qB == 23) || (qA == 15 && qB == 21) ||
    (qA == 15 && qB == 22) || (qA == 16 && qB == 21)

private def checkGrid5Ge8 : Bool :=
  let t := seg6
  allPow2 5 0 fun qA ↦ allPow2 5 0 fun qB ↦
    if qA ≤ qB then
      if qB < 31 then
        !(boxB1Ge8 32 qA qB) || !(boxB2Ge8 32 qA qB) ||
          boxSumGe8 t 6 5 8144 qA qB || isSurv5Ge8 qA qB
      else true
    else true

private theorem checkGrid5Ge8_eq_true : checkGrid5Ge8 = true := by decide

private def checkSurv7Ge8 (t : SegTree) (qA0 qB0 : ℕ) : Bool :=
  allPow2 2 0 fun da ↦ allPow2 2 0 fun db ↦
    let qA := 4 * qA0 + da
    let qB := 4 * qB0 + db
    !(boxB1Ge8 128 qA qB) || !(boxB2Ge8 128 qA qB) ||
      boxSumGe8 t 8 7 130304 qA qB

private def checkGrid7Ge8 : Bool :=
  let t := seg8
  checkSurv7Ge8 t 14 23 && checkSurv7Ge8 t 15 21 &&
    checkSurv7Ge8 t 15 22 && checkSurv7Ge8 t 16 21

private theorem checkGrid7Ge8_eq_true : checkGrid7Ge8 = true := by decide

private def boxB1D7 (qA qB : ℕ) : Bool :=
  decide (32385 ≤ 16 * (33 + qA) * (33 + qB))

private def boxB2D7 (qA qB : ℕ) : Bool :=
  decide (32385 ≤ 16 * (64 - qA) * (64 - qB))

private def boxSumD7 (t : SegTree) (qA qB : ℕ) : Bool :=
  let S := sqrtFast (8096 + (qB - qA) ^ 2)
  let cA := treePrefix 6 t (33 + qA)
  let cB := treePrefix 6 t (33 + qB)
  decide (
    (cA * 100 - 236196) * (cB * 100 - 236196) +
      383 * 7 ^ 7 * 3 ^ 9 +
      2 * (128 - qA - qB - S) * 7 ^ 15 * 3 < 10 ^ 15 * 3)

private def isSurv5D7 (qA qB : ℕ) : Bool :=
  (qA == 14 && qB == 23) || (qA == 15 && qB == 21) ||
    (qA == 15 && qB == 22) || (qA == 16 && qB == 21) || (qA == 19 && qB == 19)

private def checkGrid5D7 : Bool :=
  let t := seg6
  allPow2 5 0 fun qA ↦ allPow2 5 0 fun qB ↦
    if qA ≤ qB then
      if qB < 31 then
        !(boxB1D7 qA qB) || !(boxB2D7 qA qB) || boxSumD7 t qA qB || isSurv5D7 qA qB
      else true
    else true

private theorem checkGrid5D7_eq_true : checkGrid5D7 = true := by decide

private def checkSurvExactD7 (t : SegTree) (qA qB : ℕ) : Bool :=
  allPow2 2 0 fun rA ↦ allPow2 2 0 fun rB ↦
    let ac := 128 + 4 * qA + rA
    let bc_ := 128 + 4 * qB + rB
    let base :=
      (treePrefix 8 t ac - 236196) * (treePrefix 8 t bc_ - 236196) + 383 * 7 ^ 7 * 3 ^ 9
    allPow2 8 0 fun c ↦
      if 16 ≤ c && c ≤ ac && ac + bc_ ≤ 383 + c && 32385 ≤ (ac - c) * (bc_ - c) then
        decide (base + (383 + c - ac - bc_) * 7 ^ 15 * 3 < 10 ^ 15 * 3)
      else true

private def checkExactD7 : Bool :=
  let t := seg8
  checkSurvExactD7 t 14 23 && checkSurvExactD7 t 15 21 &&
    checkSurvExactD7 t 15 22 && checkSurvExactD7 t 16 21 && checkSurvExactD7 t 19 19

private theorem checkExactD7_eq_true : checkExactD7 = true := by decide

end BoxChecks

section SharedHelpers

private theorem F_ub_box {x q k m : ℕ} {F : ℕ → ℚ}
    (hF_mono : Monotone F)
    (hF_mul : ∀ r s, F (r * 2 ^ s) = weight73 r * (10 / 3 : ℚ) ^ s)
    (hq_lt : q ≤ 2 ^ (k + 1)) (hx_le : x ≤ q * 2 ^ m) :
    F x ≤ (colexNum73 (k + 1) q : ℚ) / (3 : ℚ) ^ (k + 1) * (10 / 3 : ℚ) ^ m := by
  have h1 : F x ≤ F (q * 2 ^ m) := hF_mono hx_le
  have hbc : ∀ i < q, bc i ≤ k + 1 := fun i hi ↦ bc_le_of_lt_pow_two (lt_of_lt_of_le hi hq_lt)
  have h2 : (3 : ℚ) ^ (k + 1) * weight73 q = (colexNum73 (k + 1) q : ℚ) :=
    mul_weight73_eq_colexNum73 hbc
  rw [hF_mul] at h1
  have h3 : weight73 q = (colexNum73 (k + 1) q : ℚ) / (3 : ℚ) ^ (k + 1) := by
    field_simp [h2]; linarith
  rw [h3] at h1
  exact h1

private theorem nat_complete_sq {T A B : ℕ} (hAB : A ≤ B) (hBT : B ≤ T) :
    4 * (T - A) * (T - B) + (B - A) ^ 2 = (2 * T - (A + B)) ^ 2 := by
  have hAT : A ≤ T := hAB.trans hBT
  have hsum : A + B ≤ 2 * T := by omega
  zify [hAB, hBT, hAT, hsum]
  ring

private theorem gaps_bound_common {a b c gaps K m W qA qB S : ℕ}
    (hS : S ^ 2 ≤ W + (qB - qA) ^ 2)
    (hlow : W * (2 ^ m) ^ 2 < 4 * (a * b))
    (hsum : a + b + c + gaps = 3 * K * 2 ^ m - 1)
    (hq_le : qA ≤ qB)
    (hAc_lo : (K + qA) * 2 ^ m ≤ a + c)
    (hBc_lo : (K + qB) * 2 ^ m ≤ b + c) :
    2 * gaps ≤ (4 * K - qA - qB - S) * 2 ^ m := by
  set A0 := (K + qA) * 2 ^ m
  set B0 := (K + qB) * 2 ^ m
  set T := a + b + c
  have ha_pos : 0 < a := by
    by_contra h
    obtain rfl : a = 0 := by omega
    simp only [zero_mul, mul_zero, Nat.not_lt_zero] at hlow
  have hb_pos : 0 < b := by
    by_contra h
    obtain rfl : b = 0 := by omega
    simp only [mul_zero, Nat.not_lt_zero] at hlow
  have hAB : A0 ≤ B0 := Nat.mul_le_mul_right _ (by omega)
  have hBT : B0 ≤ T := by omega
  have hab_le : a * b ≤ (T - A0) * (T - B0) := by
    calc
      a * b ≤ (T - B0) * (T - A0) := Nat.mul_le_mul (by omega) (by omega)
      _ = (T - A0) * (T - B0) := Nat.mul_comm _ _
  have hsq := nat_complete_sq hAB hBT
  have hBA : B0 - A0 = (qB - qA) * 2 ^ m := by
    dsimp [A0, B0]; rw [← Nat.sub_mul]; congr 1; omega
  have hSm_lt : (S * 2 ^ m) ^ 2 < (2 * T - (A0 + B0)) ^ 2 := by
    have h1 : (S * 2 ^ m) ^ 2 ≤ (W + (qB - qA) ^ 2) * (2 ^ m) ^ 2 := by
      calc
        (S * 2 ^ m) ^ 2 = S ^ 2 * (2 ^ m) ^ 2 := by ring
        _ ≤ _ := by gcongr
    have h2 : (W + (qB - qA) ^ 2) * (2 ^ m) ^ 2 = W * (2 ^ m) ^ 2 + (B0 - A0) ^ 2 := by
      rw [hBA]; ring
    linarith [h1, h2, hlow, hab_le, hsq]
  have hSm_val : S * 2 ^ m < 2 * T - (A0 + B0) := by
    by_contra hle; push Not at hle
    have : (2 * T - (A0 + B0)) ^ 2 ≤ (S * 2 ^ m) ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have hAB_sum : A0 + B0 = (2 * K + qA + qB) * 2 ^ m := by dsimp [A0, B0]; ring
  have h2T_gt : (2 * K + qA + qB + S) * 2 ^ m < 2 * T := by
    rw [hAB_sum] at hSm_val
    have : (2 * K + qA + qB + S) * 2 ^ m = (2 * K + qA + qB) * 2 ^ m + S * 2 ^ m := by ring
    omega
  have hKm_pos : 0 < K * 2 ^ m := by
    by_contra h
    have h0 : K * 2 ^ m = 0 := by omega
    rcases Nat.mul_eq_zero.mp h0 with hK | h2m
    · rw [hK] at hsum; omega
    · exact absurd h2m (pow_ne_zero m (by decide))
  have h6 : 6 * K * 2 ^ m = 2 * (3 * K * 2 ^ m) := by ring
  have hT_lt : 2 * T < 6 * K * 2 ^ m := by omega
  have hmul_lt : (2 * K + qA + qB + S) * 2 ^ m < 6 * K * 2 ^ m := lt_trans h2T_gt hT_lt
  have h4K : qA + qB + S < 4 * K := by
    have hlt := Nat.lt_of_mul_lt_mul_right hmul_lt
    omega
  have h2g : 2 * gaps < (4 * K - qA - qB - S) * 2 ^ m := by
    have hle6 : 2 * T + 2 * gaps ≤ 6 * K * 2 ^ m := by omega
    have heq :
        6 * K * 2 ^ m - (2 * K + qA + qB + S) * 2 ^ m = (4 * K - qA - qB - S) * 2 ^ m := by
      rw [← Nat.sub_mul]; congr 1; omega
    omega
  exact h2g.le

end SharedHelpers

section OddLargeDGe8

private theorem hprod_lower_ge8 {d a b : ℕ} (hd : 8 ≤ d)
    (hprod : (2 ^ d - 1) * (2 ^ (d + 1) - 1) ≤ a * b) :
    509 * 2 ^ (2 * d) < 256 * (a * b) := by
  have h256 : 256 ≤ 2 ^ d :=
    (show 256 = 2 ^ 8 by decide) ▸ Nat.pow_le_pow_right (by decide) hd
  have h1 : 1 ≤ 2 ^ d := by omega
  have h2 : 1 ≤ 2 ^ (d + 1) := by
    have : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  zify [h1, h2] at hprod ⊢
  have h2d : (2 : ℤ) ^ (2 * d) = ((2 : ℤ) ^ d) ^ 2 := by rw [mul_comm 2 d, pow_mul]
  have h2d1 : (2 : ℤ) ^ (d + 1) = 2 * (2 : ℤ) ^ d := by rw [pow_succ]; ring
  have h256z : (256 : ℤ) ≤ (2 : ℤ) ^ d := by exact_mod_cast h256
  nlinarith

private theorem box_b1_of_ge8 {d a b c : ℕ} (k : ℕ) {qA qB : ℕ} (hd : 8 ≤ d) (hkd : k ≤ d)
    (hprod : (2 ^ d - 1) * (2 ^ (d + 1) - 1) ≤ a * b)
    (hAc_hi : a + c < (2 ^ k + qA + 1) * 2 ^ (d - k))
    (hBc_hi : b + c < (2 ^ k + qB + 1) * 2 ^ (d - k)) :
    509 * (2 ^ k) ^ 2 < 256 * (2 ^ k + qA + 1) * (2 ^ k + qB + 1) := by
  have hlow := hprod_lower_ge8 hd hprod
  have hab_lt : a * b < (2 ^ k + qA + 1) * (2 ^ k + qB + 1) * (2 ^ (d - k)) ^ 2 := by
    calc
      a * b < ((2 ^ k + qA + 1) * 2 ^ (d - k)) * ((2 ^ k + qB + 1) * 2 ^ (d - k)) :=
        Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
      _ = _ := by ring
  have h2d : 2 ^ (2 * d) = (2 ^ k) ^ 2 * (2 ^ (d - k)) ^ 2 := by
    rw [show 2 * d = 2 * k + 2 * (d - k) by omega, pow_add, mul_comm 2 k, mul_comm 2 (d - k),
      pow_mul, pow_mul]
  have hmul :
      509 * (2 ^ k) ^ 2 * (2 ^ (d - k)) ^ 2 <
        256 * (2 ^ k + qA + 1) * (2 ^ k + qB + 1) * (2 ^ (d - k)) ^ 2 := by
    linarith [hlow, hab_lt, h2d]
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem box_b2_of_ge8 {d a b c gaps : ℕ} (k : ℕ) {qA qB : ℕ} (hd : 8 ≤ d) (hkd : k ≤ d)
    (hprod : (2 ^ d - 1) * (2 ^ (d + 1) - 1) ≤ a * b)
    (hsum : a + b + c + gaps = 3 * 2 ^ d - 1)
    (hAc_lo : (2 ^ k + qA) * 2 ^ (d - k) ≤ a + c)
    (hBc_lo : (2 ^ k + qB) * 2 ^ (d - k) ≤ b + c)
    (hqA_ub : qA ≤ 2 * 2 ^ k) (hqB_ub : qB ≤ 2 * 2 ^ k) :
    509 * (2 ^ k) ^ 2 < 256 * (2 * 2 ^ k - qA) * (2 * 2 ^ k - qB) := by
  have hlow := hprod_lower_ge8 hd hprod
  have h2d_split : 2 ^ d = 2 ^ k * 2 ^ (d - k) := by rw [← pow_add, Nat.add_sub_of_le hkd]
  rw [h2d_split] at hsum
  have hpow_pos : 0 < 2 ^ k * 2 ^ (d - k) := by positivity
  have hsplit3 : 3 * (2 ^ k * 2 ^ (d - k)) =
      2 * 2 ^ k * 2 ^ (d - k) + 2 ^ k * 2 ^ (d - k) := by ring
  rw [Nat.add_mul] at hAc_lo hBc_lo
  have hqB_mul := Nat.mul_le_mul_right (2 ^ (d - k)) hqB_ub
  have hqA_mul := Nat.mul_le_mul_right (2 ^ (d - k)) hqA_ub
  have ha_lt : a < (2 * 2 ^ k - qB) * 2 ^ (d - k) := by rw [Nat.sub_mul]; omega
  have hb_lt : b < (2 * 2 ^ k - qA) * 2 ^ (d - k) := by rw [Nat.sub_mul]; omega
  have hab_lt : a * b < (2 * 2 ^ k - qA) * (2 * 2 ^ k - qB) * (2 ^ (d - k)) ^ 2 := by
    calc
      a * b < ((2 * 2 ^ k - qB) * 2 ^ (d - k)) * ((2 * 2 ^ k - qA) * 2 ^ (d - k)) :=
        Nat.mul_lt_mul_of_lt_of_lt ha_lt hb_lt
      _ = _ := by ring
  have h2d : 2 ^ (2 * d) = (2 ^ k) ^ 2 * (2 ^ (d - k)) ^ 2 := by
    rw [show 2 * d = 2 * k + 2 * (d - k) by omega, pow_add, mul_comm 2 k, mul_comm 2 (d - k),
      pow_mul, pow_mul]
  have hmul :
      509 * (2 ^ k) ^ 2 * (2 ^ (d - k)) ^ 2 <
        256 * (2 * 2 ^ k - qA) * (2 * 2 ^ k - qB) * (2 ^ (d - k)) ^ 2 := by
    linarith [hlow, hab_lt, h2d]
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem oddLarge_d_ge8_of_box {d a b c gaps W qA qB : ℕ} (k : ℕ) {F : ℕ → ℚ}
    (hd : 8 ≤ d) (hk5 : 5 ≤ k) (hkd : k ≤ d)
    (hW : 256 * W = 4 * 509 * (2 ^ k) ^ 2)
    (hF_mono : Monotone F)
    (hF_mul : ∀ q m, F (q * 2 ^ m) = weight73 q * (10 / 3 : ℚ) ^ m)
    (hprod : (2 ^ d - 1) * (2 ^ (d + 1) - 1) ≤ a * b)
    (hsum : a + b + c + gaps = 3 * 2 ^ d - 1)
    (hq_le : qA ≤ qB) (hqB_ub : 2 ^ k + qB + 1 ≤ 2 ^ (k + 1))
    (hAc_lo : (2 ^ k + qA) * 2 ^ (d - k) ≤ a + c)
    (hAc_hi : a + c < (2 ^ k + qA + 1) * 2 ^ (d - k))
    (hBc_lo : (2 ^ k + qB) * 2 ^ (d - k) ≤ b + c)
    (hBc_hi : b + c < (2 ^ k + qB + 1) * 2 ^ (d - k))
    (hchk :
      colexNum73 (k + 1) (2 ^ k + qA + 1) * colexNum73 (k + 1) (2 ^ k + qB + 1) *
        (2 * 2 ^ k * 5 ^ 8) +
        9 * 21 ^ 8 * (3 * 2 * 2 ^ k * 10 ^ (2 * k + 1 - 9)) +
        (4 * 2 ^ k - qA - qB - sqrtFast (W + (qB - qA) ^ 2)) *
          7 ^ 17 * (3 * 10 ^ (2 * k + 1 - 9)) ≤
        3 * 2 * 2 ^ k * 10 ^ (2 * k + 1) * 5 ^ 8) :
    F (a + c) * F (b + c) + (3 * (2 : ℚ) ^ d - 1) * (7 / 3 : ℚ) ^ d +
      (gaps : ℚ) * (7 / 3 : ℚ) ^ (2 * d + 1) < (10 / 3 : ℚ) ^ (2 * d + 1) := by
  set K := 2 ^ k
  set m := d - k
  set S := sqrtFast (W + (qB - qA) ^ 2)
  set cA := colexNum73 (k + 1) (K + qA + 1)
  set cB := colexNum73 (k + 1) (K + qB + 1)
  set numG := 4 * K - qA - qB - S
  have h2d_eq : 2 ^ d = K * 2 ^ m := by rw [← pow_add, Nat.add_sub_of_le hkd]
  have hF0 : F 0 = 0 := by have h := hF_mul 0 0; simpa [weight73] using h
  have hFA_ub := F_ub_box hF_mono hF_mul (x := a + c) (k := k) (q := K + qA + 1) (m := m)
    (by omega) hAc_hi.le
  have hFB_ub := F_ub_box hF_mono hF_mul (x := b + c) (k := k) (q := K + qB + 1) (m := m)
    hqB_ub hBc_hi.le
  have hFprod :
      F (a + c) * F (b + c) ≤
        ((cA * cB : ℕ) : ℚ) / (3 * (10 : ℚ) ^ (2 * k + 1)) * (10 / 3 : ℚ) ^ (2 * d + 1) := by
    have h1 := mul_le_mul hFA_ub hFB_ub (hF0 ▸ hF_mono (Nat.zero_le _)) (by positivity)
    refine h1.trans_eq ?_
    have hpowm : (10 / 3 : ℚ) ^ (2 * m) = (10 / 3 : ℚ) ^ m * (10 / 3 : ℚ) ^ m := by
      rw [two_mul, pow_add]
    have hpowk : (10 / 3 : ℚ) ^ (2 * k + 1) =
        (10 : ℚ) ^ (2 * k + 1) / (3 * (3 : ℚ) ^ k * (3 : ℚ) ^ k) := by
      rw [div_pow, pow_succ (3 : ℚ) (2 * k), two_mul k, pow_add]; ring
    conv_rhs =>
      rw [show 2 * d + 1 = 2 * m + (2 * k + 1) by omega]
      rw [pow_add (10 / 3 : ℚ) (2 * m) (2 * k + 1), hpowm, hpowk]
    rw [pow_succ (3 : ℚ) k, Nat.cast_mul]
    dsimp only [cA, cB]
    field_simp
  have h10_split : (10 / 3 : ℚ) ^ (2 * d + 1) = (10 / 3 : ℚ) * ((10 / 3 : ℚ) ^ 2) ^ d := by
    rw [pow_add, pow_mul]; ring
  have hlin_lt :
      (3 * (2 : ℚ) ^ d - 1) * (7 / 3 : ℚ) ^ d <
        (9 * (21 : ℚ) ^ 8 / ((10 : ℚ) ^ 9 * (5 : ℚ) ^ 8)) * (10 / 3 : ℚ) ^ (2 * d + 1) := by
    have h73pos : (0 : ℚ) < (7 / 3 : ℚ) ^ d := by positivity
    have hid : 3 * (2 : ℚ) ^ d * (7 / 3 : ℚ) ^ d =
        ((9 / 10 : ℚ) * (21 / 50 : ℚ) ^ d) * (10 / 3 : ℚ) ^ (2 * d + 1) := by
      have hbase : (10 / 3 : ℚ) ^ 2 * (21 / 50 : ℚ) = 2 * (7 / 3 : ℚ) := by norm_num
      rw [h10_split]
      calc
        _ = 3 * (2 * (7 / 3 : ℚ)) ^ d := by rw [mul_pow]; ring
        _ = 3 * ((10 / 3 : ℚ) ^ 2 * (21 / 50 : ℚ)) ^ d := by rw [hbase]
        _ = _ := by rw [mul_pow]; ring
    have h21_le : (21 / 50 : ℚ) ^ d ≤ (21 / 50 : ℚ) ^ 8 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
    have hcoef : (9 / 10 : ℚ) * (21 / 50 : ℚ) ^ d ≤
        9 * (21 : ℚ) ^ 8 / ((10 : ℚ) ^ 9 * (5 : ℚ) ^ 8) := by
      have : (9 / 10 : ℚ) * (21 / 50 : ℚ) ^ 8 =
          9 * (21 : ℚ) ^ 8 / ((10 : ℚ) ^ 9 * (5 : ℚ) ^ 8) := by norm_num
      linarith [this, h21_le]
    have hM : (0 : ℚ) ≤ (10 / 3 : ℚ) ^ (2 * d + 1) := by positivity
    calc
      (3 * (2 : ℚ) ^ d - 1) * (7 / 3 : ℚ) ^ d
          < ((9 / 10 : ℚ) * (21 / 50 : ℚ) ^ d) * (10 / 3 : ℚ) ^ (2 * d + 1) := by linarith [hid]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hM
  have hgaps_ub :
      (gaps : ℚ) * (7 / 3 : ℚ) ^ (2 * d + 1) ≤
        ((numG : ℚ) * (7 : ℚ) ^ 17 / (2 * (K : ℚ) * (10 : ℚ) ^ 9 * (5 : ℚ) ^ 8)) *
          (10 / 3 : ℚ) ^ (2 * d + 1) := by
    have hlow := hprod_lower_ge8 hd hprod
    have h2d : 2 ^ (2 * d) = K ^ 2 * (2 ^ m) ^ 2 := by
      rw [show 2 * d = 2 * k + 2 * m by omega, pow_add, mul_comm 2 k, mul_comm 2 m,
        pow_mul, pow_mul]
    have hW_lt : W * (2 ^ m) ^ 2 < 4 * (a * b) := by
      have : 256 * (W * (2 ^ m) ^ 2) = 4 * (509 * 2 ^ (2 * d)) := by
        rw [h2d]; calc 256 * (W * (2 ^ m) ^ 2) = (256 * W) * (2 ^ m) ^ 2 := by ring
        _ = _ := by rw [hW]; ring
      omega
    have h2g := gaps_bound_common (K := K) (sqrtFast_sq _) hW_lt
      (by rw [mul_assoc 3 K (2 ^ m), ← h2d_eq]; exact hsum) hq_le hAc_lo hBc_lo
    have h2Kg : 2 * K * gaps ≤ numG * 2 ^ d := by rw [h2d_eq]; nlinarith
    have h2dpos : (0 : ℚ) < (2 : ℚ) ^ d := by positivity
    have hKpos : (0 : ℚ) < (K : ℚ) := by positivity
    have hg_rat : (gaps : ℚ) / (2 : ℚ) ^ d ≤ (numG : ℚ) / (2 * (K : ℚ)) := by
      have hq : (2 : ℚ) * (K : ℚ) * (gaps : ℚ) ≤ (numG : ℚ) * (2 : ℚ) ^ d := by exact_mod_cast h2Kg
      rw [div_le_div_iff₀ h2dpos (by positivity)]; nlinarith
    have h49_le : (49 / 50 : ℚ) ^ d ≤ (49 / 50 : ℚ) ^ 8 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
    have h73_id : (7 / 3 : ℚ) ^ (2 * d + 1) =
        ((7 / 10 : ℚ) * (49 / 50 : ℚ) ^ d / (2 : ℚ) ^ d) * (10 / 3 : ℚ) ^ (2 * d + 1) := by
      have hbase : (49 / 50 : ℚ) * (10 / 3 : ℚ) ^ 2 = 2 * (7 / 3 : ℚ) ^ 2 := by norm_num
      have h2d0 : (2 : ℚ) ^ d ≠ 0 := by positivity
      rw [h10_split, pow_add (7 / 3 : ℚ) (2 * d) 1, pow_mul (7 / 3 : ℚ) 2 d]
      calc
        ((7 / 3 : ℚ) ^ 2) ^ d * (7 / 3 : ℚ) ^ 1
            = (7 / 3 : ℚ) * (2 * (7 / 3 : ℚ) ^ 2) ^ d / (2 : ℚ) ^ d := by
          rw [mul_pow]; field_simp
        _ = (7 / 3 : ℚ) * ((49 / 50 : ℚ) * (10 / 3 : ℚ) ^ 2) ^ d / (2 : ℚ) ^ d := by rw [hbase]
        _ = _ := by rw [mul_pow]; ring
    have hcoef_le : (gaps : ℚ) * ((7 / 10 : ℚ) * (49 / 50 : ℚ) ^ d / (2 : ℚ) ^ d) ≤
        (numG : ℚ) * (7 : ℚ) ^ 17 / (2 * (K : ℚ) * (10 : ℚ) ^ 9 * (5 : ℚ) ^ 8) := by
      have h49eq : (7 / 10 : ℚ) * (49 / 50 : ℚ) ^ 8 =
          (7 : ℚ) ^ 17 / ((10 : ℚ) ^ 9 * (5 : ℚ) ^ 8) := by norm_num
      have hK0 : (K : ℚ) ≠ 0 := by positivity
      calc
        _ = ((gaps : ℚ) / (2 : ℚ) ^ d) * ((7 / 10 : ℚ) * (49 / 50 : ℚ) ^ d) := by ring
        _ ≤ ((numG : ℚ) / (2 * (K : ℚ))) * ((7 / 10 : ℚ) * (49 / 50 : ℚ) ^ 8) := by gcongr
        _ = _ := by rw [h49eq]; field_simp
    have hM : (0 : ℚ) ≤ (10 / 3 : ℚ) ^ (2 * d + 1) := by positivity
    calc
      (gaps : ℚ) * (7 / 3 : ℚ) ^ (2 * d + 1)
          = ((gaps : ℚ) * ((7 / 10 : ℚ) * (49 / 50 : ℚ) ^ d / (2 : ℚ) ^ d)) *
              (10 / 3 : ℚ) ^ (2 * d + 1) := by rw [h73_id]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef_le hM
  have hsum_coef :
      ((cA * cB : ℕ) : ℚ) / (3 * (10 : ℚ) ^ (2 * k + 1)) +
        9 * (21 : ℚ) ^ 8 / ((10 : ℚ) ^ 9 * (5 : ℚ) ^ 8) +
        (numG : ℚ) * (7 : ℚ) ^ 17 / (2 * (K : ℚ) * (10 : ℚ) ^ 9 * (5 : ℚ) ^ 8) ≤ 1 := by
    have hD_pos : (0 : ℚ) < 3 * 2 * (K : ℚ) * (10 : ℚ) ^ (2 * k + 1) * (5 : ℚ) ^ 8 := by positivity
    have hchk_q :
        ((cA * cB : ℕ) : ℚ) * (2 * (K : ℚ) * (5 : ℚ) ^ 8) +
          9 * (21 : ℚ) ^ 8 * (3 * 2 * (K : ℚ) * (10 : ℚ) ^ (2 * k + 1 - 9)) +
          (numG : ℚ) * (7 : ℚ) ^ 17 * (3 * (10 : ℚ) ^ (2 * k + 1 - 9)) ≤
          3 * 2 * (K : ℚ) * (10 : ℚ) ^ (2 * k + 1) * (5 : ℚ) ^ 8 := by exact_mod_cast hchk
    have h10s : (10 : ℚ) ^ (2 * k + 1) = (10 : ℚ) ^ 9 * (10 : ℚ) ^ (2 * k + 1 - 9) := by
      rw [← pow_add]; congr 1; omega
    have hK0 : (K : ℚ) ≠ 0 := by positivity
    rw [← div_le_one hD_pos] at hchk_q
    refine le_of_eq_of_le ?_ hchk_q
    rw [h10s]; field_simp
  have hM_pos : (0 : ℚ) < (10 / 3 : ℚ) ^ (2 * d + 1) := by positivity
  calc
    F (a + c) * F (b + c) + (3 * (2 : ℚ) ^ d - 1) * (7 / 3 : ℚ) ^ d +
        (gaps : ℚ) * (7 / 3 : ℚ) ^ (2 * d + 1)
        < (((cA * cB : ℕ) : ℚ) / (3 * (10 : ℚ) ^ (2 * k + 1)) +
            9 * (21 : ℚ) ^ 8 / ((10 : ℚ) ^ 9 * (5 : ℚ) ^ 8) +
            (numG : ℚ) * (7 : ℚ) ^ 17 / (2 * (K : ℚ) * (10 : ℚ) ^ 9 * (5 : ℚ) ^ 8)) *
          (10 / 3 : ℚ) ^ (2 * d + 1) := by linarith [hFprod, hlin_lt, hgaps_ub]
    _ ≤ 1 * (10 / 3 : ℚ) ^ (2 * d + 1) := mul_le_mul_of_nonneg_right hsum_coef hM_pos.le
    _ = _ := one_mul _

private theorem oddLarge_d_ge8_rat_ordered {d a b c gaps : ℕ} {F : ℕ → ℚ}
    (hd : 8 ≤ d)
    (hF_mono : Monotone F)
    (hF_mul : ∀ q m, F (q * 2 ^ m) = weight73 q * (10 / 3 : ℚ) ^ m)
    (ha_lb : 2 ^ d < a + c) (_ha_ub : a + c < 2 ^ (d + 1) - 2 ^ (d - 5))
    (_hb_lb : 2 ^ d < b + c) (hb_ub : b + c < 2 ^ (d + 1) - 2 ^ (d - 5))
    (hab_le : a + c ≤ b + c)
    (hprod : (2 ^ d - 1) * (2 ^ (d + 1) - 1) ≤ a * b)
    (hsum : a + b + c + gaps = 3 * 2 ^ d - 1) :
    F (a + c) * F (b + c) + (3 * (2 : ℚ) ^ d - 1) * (7 / 3 : ℚ) ^ d +
      (gaps : ℚ) * (7 / 3 : ℚ) ^ (2 * d + 1) < (10 / 3 : ℚ) ^ (2 * d + 1) := by
  set m5 := d - 5
  have h2d_5 : 2 ^ d = 32 * 2 ^ m5 := by
    rw [show d = 5 + m5 by omega, pow_add]; norm_num
  have h2d1_5 : 2 ^ (d + 1) - 2 ^ (d - 5) = 63 * 2 ^ m5 := by
    have h1 : 2 ^ (d + 1) = 64 * 2 ^ m5 := by
      rw [show d + 1 = 6 + m5 by omega, pow_add]; norm_num
    rw [h1]; change 64 * 2 ^ m5 - 2 ^ m5 = 63 * 2 ^ m5; omega
  set uA5 := (a + c) / 2 ^ m5
  set uB5 := (b + c) / 2 ^ m5
  have hm5_pos : 0 < 2 ^ m5 := by positivity
  have huA5_lo : 32 ≤ uA5 := (Nat.le_div_iff_mul_le hm5_pos).mpr (h2d_5 ▸ ha_lb.le)
  have huB5_hi : uB5 < 63 := (Nat.div_lt_iff_lt_mul hm5_pos).mpr (h2d1_5 ▸ hb_ub)
  have hu5_le : uA5 ≤ uB5 := Nat.div_le_div_right hab_le
  set qA5 := uA5 - 32
  set qB5 := uB5 - 32
  have hq5_le : qA5 ≤ qB5 := by omega
  have hqB5_lt : qB5 < 31 := by omega
  have hAc5_lo : (2 ^ 5 + qA5) * 2 ^ m5 ≤ a + c := by
    rw [show 2 ^ 5 + qA5 = uA5 by omega]; exact Nat.div_mul_le_self _ _
  have hAc5_hi : a + c < (2 ^ 5 + qA5 + 1) * 2 ^ m5 := by
    rw [show 2 ^ 5 + qA5 + 1 = uA5 + 1 by omega, Nat.add_mul, one_mul]
    exact Nat.lt_div_mul_add hm5_pos
  have hBc5_lo : (2 ^ 5 + qB5) * 2 ^ m5 ≤ b + c := by
    rw [show 2 ^ 5 + qB5 = uB5 by omega]; exact Nat.div_mul_le_self _ _
  have hBc5_hi : b + c < (2 ^ 5 + qB5 + 1) * 2 ^ m5 := by
    rw [show 2 ^ 5 + qB5 + 1 = uB5 + 1 by omega, Nat.add_mul, one_mul]
    exact Nat.lt_div_mul_add hm5_pos
  have hB1_5 : boxB1Ge8 32 qA5 qB5 = true := by
    simpa [boxB1Ge8] using box_b1_of_ge8 5 hd (by omega) hprod hAc5_hi hBc5_hi
  have hB2_5 : boxB2Ge8 32 qA5 qB5 = true := by
    simpa [boxB2Ge8] using box_b2_of_ge8 5 hd (by omega) hprod hsum hAc5_lo hBc5_lo
      (by change qA5 ≤ 64; omega) (by change qB5 ≤ 64; omega)
  have hcase5 := allPow2_spec 5 0 _
    (allPow2_spec 5 0 _ checkGrid5Ge8_eq_true qA5 (Nat.zero_le _) (by omega))
    qB5 (Nat.zero_le _) (by omega)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hq5_le h,
    ite_eq_left_iff.mpr fun h ↦ absurd hqB5_lt h] at hcase5
  simp only [hB1_5, hB2_5, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hcase5
  rcases hcase5 with hsum5 | hsurv5
  · simp only [boxSumGe8, decide_eq_true_eq] at hsum5
    rw [treePrefix_seg6 (by change 32 + qA5 + 1 ≤ 64; omega),
      treePrefix_seg6 (by change 32 + qB5 + 1 ≤ 64; omega)] at hsum5
    exact oddLarge_d_ge8_of_box 5 hd (by omega) (by omega) (by decide) hF_mono hF_mul hprod hsum
      hq5_le (by change 32 + qB5 + 1 ≤ 64; omega) hAc5_lo hAc5_hi hBc5_lo hBc5_hi hsum5
  · set m7 := d - 7
    have hm7_pos : 0 < 2 ^ m7 := by positivity
    have hm5_eq : 2 ^ m5 = 4 * 2 ^ m7 := by
      rw [show m5 = 2 + m7 by omega, pow_add]; norm_num
    have h2d_7 : 2 ^ d = 128 * 2 ^ m7 := by rw [h2d_5, hm5_eq]; ring
    have h2d1_7 : 2 ^ (d + 1) - 2 ^ (d - 5) = 252 * 2 ^ m7 := by rw [h2d1_5, hm5_eq]; ring
    set uA7 := (a + c) / 2 ^ m7
    set uB7 := (b + c) / 2 ^ m7
    have huA7_lo : 128 ≤ uA7 := (Nat.le_div_iff_mul_le hm7_pos).mpr (h2d_7 ▸ ha_lb.le)
    have huB7_hi : uB7 < 252 := (Nat.div_lt_iff_lt_mul hm7_pos).mpr (h2d1_7 ▸ hb_ub)
    have hu7_le : uA7 ≤ uB7 := Nat.div_le_div_right hab_le
    set qA7 := uA7 - 128
    set qB7 := uB7 - 128
    have hq7_le : qA7 ≤ qB7 := by omega
    have hqB7_lt : qB7 < 124 := by omega
    have hdivA : uA5 = uA7 / 4 := by
      dsimp [uA5, uA7]; rw [hm5_eq, mul_comm 4 (2 ^ m7), Nat.div_div_eq_div_mul]
    have hdivB : uB5 = uB7 / 4 := by
      dsimp [uB5, uB7]; rw [hm5_eq, mul_comm 4 (2 ^ m7), Nat.div_div_eq_div_mul]
    have hqA_div : qA7 / 4 = qA5 := by omega
    have hqB_div : qB7 / 4 = qB5 := by omega
    have hAc7_lo : (2 ^ 7 + qA7) * 2 ^ m7 ≤ a + c := by
      rw [show 2 ^ 7 + qA7 = uA7 by omega]; exact Nat.div_mul_le_self _ _
    have hAc7_hi : a + c < (2 ^ 7 + qA7 + 1) * 2 ^ m7 := by
      rw [show 2 ^ 7 + qA7 + 1 = uA7 + 1 by omega, Nat.add_mul, one_mul]
      exact Nat.lt_div_mul_add hm7_pos
    have hBc7_lo : (2 ^ 7 + qB7) * 2 ^ m7 ≤ b + c := by
      rw [show 2 ^ 7 + qB7 = uB7 by omega]; exact Nat.div_mul_le_self _ _
    have hBc7_hi : b + c < (2 ^ 7 + qB7 + 1) * 2 ^ m7 := by
      rw [show 2 ^ 7 + qB7 + 1 = uB7 + 1 by omega, Nat.add_mul, one_mul]
      exact Nat.lt_div_mul_add hm7_pos
    have hB1_7 : boxB1Ge8 128 qA7 qB7 = true := by
      simpa [boxB1Ge8] using box_b1_of_ge8 7 hd (by omega) hprod hAc7_hi hBc7_hi
    have hB2_7 : boxB2Ge8 128 qA7 qB7 = true := by
      simpa [boxB2Ge8] using box_b2_of_ge8 7 hd (by omega) hprod hsum hAc7_lo hBc7_lo
        (by change qA7 ≤ 256; omega) (by change qB7 ≤ 256; omega)
    have hgrid7 := checkGrid7Ge8_eq_true
    simp only [checkGrid7Ge8, Bool.and_eq_true] at hgrid7
    have hsurv_ok : checkSurv7Ge8 seg8 qA5 qB5 = true := by
      simp only [isSurv5Ge8, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsurv5
      rcases hsurv5 with ((⟨hqA, hqB⟩ | ⟨hqA, hqB⟩) | ⟨hqA, hqB⟩) | ⟨hqA, hqB⟩ <;> rw [hqA, hqB]
      · exact hgrid7.1.1.1
      · exact hgrid7.1.1.2
      · exact hgrid7.1.2
      · exact hgrid7.2
    have hcase7 := allPow2_spec 2 0 _
      (allPow2_spec 2 0 _ hsurv_ok (qA7 % 4) (Nat.zero_le _) (Nat.mod_lt _ (by decide)))
      (qB7 % 4) (Nat.zero_le _) (Nat.mod_lt _ (by decide))
    rw [show 4 * qA5 + qA7 % 4 = qA7 by rw [← hqA_div]; exact Nat.div_add_mod qA7 4,
      show 4 * qB5 + qB7 % 4 = qB7 by rw [← hqB_div]; exact Nat.div_add_mod qB7 4] at hcase7
    simp only [hB1_7, hB2_7, Bool.not_true, Bool.false_or, boxSumGe8, decide_eq_true_eq] at hcase7
    rw [treePrefix_seg8 (by change 128 + qA7 + 1 ≤ 256; omega),
      treePrefix_seg8 (by change 128 + qB7 + 1 ≤ 256; omega)] at hcase7
    exact oddLarge_d_ge8_of_box 7 hd (by omega) (by omega) (by decide) hF_mono hF_mul hprod hsum
      hq7_le (by change 128 + qB7 + 1 ≤ 256; omega) hAc7_lo hAc7_hi hBc7_lo hBc7_hi hcase7

/-- Colex-weight arithmetic inequality for the odd large-intersection case when $d \ge 8$. -/
theorem oddLarge_d_ge8_rat {d a b c gaps : ℕ} {F : ℕ → ℚ}
    (hd : 8 ≤ d)
    (hF_mono : Monotone F)
    (hF_mul :
      ∀ q m, F (q * 2 ^ m) = (∑ i ∈ Finset.range q, (7 / 3 : ℚ) ^ bc i) * (10 / 3 : ℚ) ^ m)
    (ha_lb : 2 ^ d < a + c) (ha_ub : a + c < 2 ^ (d + 1) - 2 ^ (d - 5))
    (hb_lb : 2 ^ d < b + c) (hb_ub : b + c < 2 ^ (d + 1) - 2 ^ (d - 5))
    (hprod : (2 ^ d - 1) * (2 ^ (d + 1) - 1) ≤ a * b)
    (hsum : a + b + c + gaps = 3 * 2 ^ d - 1) :
    F (a + c) * F (b + c) + (3 * (2 : ℚ) ^ d - 1) * (7 / 3 : ℚ) ^ d +
      (gaps : ℚ) * (7 / 3 : ℚ) ^ (2 * d + 1) < (10 / 3 : ℚ) ^ (2 * d + 1) := by
  have hF_mul' : ∀ q m, F (q * 2 ^ m) = weight73 q * (10 / 3 : ℚ) ^ m := hF_mul
  rcases le_total (a + c) (b + c) with hab | hba
  · exact oddLarge_d_ge8_rat_ordered hd hF_mono hF_mul' ha_lb ha_ub hb_lb hb_ub hab hprod hsum
  · have h := oddLarge_d_ge8_rat_ordered hd hF_mono hF_mul' hb_lb hb_ub ha_lb ha_ub hba
      (by rw [mul_comm b a]; exact hprod) (by rw [add_comm b a]; exact hsum)
    simpa [mul_comm] using h

end OddLargeDGe8

section OddLargeD7

private theorem F_gt_36 {x : ℕ} {F : ℕ → ℚ}
    (hF_mono : Monotone F)
    (hF_mul : ∀ q m, F (q * 2 ^ m) = weight73 q * (10 / 3 : ℚ) ^ m)
    (hx : 128 ≤ x) : 36 < F x := by
  have hF128 : (10 / 3 : ℚ) ^ 7 = F 128 := by
    have := hF_mul 1 7; simpa [weight73] using this.symm
  exact lt_of_lt_of_le ((by norm_num : (36 : ℚ) < (10 / 3 : ℚ) ^ 7).trans_eq hF128) (hF_mono hx)

private theorem oddLarge_d7_of_box {a b c gaps qA qB : ℕ} {F : ℕ → ℚ}
    (hF_mono : Monotone F)
    (hF_mul : ∀ q m, F (q * 2 ^ m) = weight73 q * (10 / 3 : ℚ) ^ m)
    (hprod : 127 * 255 ≤ a * b)
    (hsum : a + b + c + gaps = 383)
    (hq_le : qA ≤ qB) (hqB_lt : qB < 31)
    (hAc_lo : (32 + qA) * 4 ≤ a + c) (hAc_hi : a + c < (32 + qA + 1) * 4)
    (hBc_lo : (32 + qB) * 4 ≤ b + c) (hBc_hi : b + c < (32 + qB + 1) * 4)
    (hchk :
      (colexNum73 6 (33 + qA) * 100 - 236196) * (colexNum73 6 (33 + qB) * 100 - 236196) +
        383 * 7 ^ 7 * 3 ^ 9 +
        2 * (128 - qA - qB - sqrtFast (8096 + (qB - qA) ^ 2)) * 7 ^ 15 * 3 <
        10 ^ 15 * 3) :
    (F (a + c) - 36) * (F (b + c) - 36) + 383 * (7 / 3 : ℚ) ^ 7 +
      (gaps : ℚ) * (7 / 3 : ℚ) ^ 15 < (10 / 3 : ℚ) ^ 15 := by
  set S := sqrtFast (8096 + (qB - qA) ^ 2)
  set cA := colexNum73 6 (33 + qA)
  set cB := colexNum73 6 (33 + qB)
  set gUB := 2 * (128 - qA - qB - S)
  have hFA_ge := F_gt_36 hF_mono hF_mul (x := a + c) (by omega)
  have hFB_ge := F_gt_36 hF_mono hF_mul (x := b + c) (by omega)
  have hFA_ub : F (a + c) ≤ (cA : ℚ) * 100 / 3 ^ 8 := by
    have h := F_ub_box hF_mono hF_mul (x := a + c) (k := 5) (q := 33 + qA) (m := 2)
      (by change 33 + qA ≤ 64; omega) (by norm_num; omega)
    exact h.trans_eq (by ring)
  have hFB_ub : F (b + c) ≤ (cB : ℚ) * 100 / 3 ^ 8 := by
    have h := F_ub_box hF_mono hF_mul (x := b + c) (k := 5) (q := 33 + qB) (m := 2)
      (by change 33 + qB ≤ 64; omega) (by norm_num; omega)
    exact h.trans_eq (by ring)
  have hcA_ge : 236196 ≤ cA * 100 := by
    exact_mod_cast (by linarith [hFA_ge, hFA_ub] : (236196 : ℚ) ≤ (cA : ℚ) * 100)
  have hcB_ge : 236196 ≤ cB * 100 := by
    exact_mod_cast (by linarith [hFB_ge, hFB_ub] : (236196 : ℚ) ≤ (cB : ℚ) * 100)
  have hFprod :
      (F (a + c) - 36) * (F (b + c) - 36) ≤
        (((cA * 100 - 236196) * (cB * 100 - 236196) : ℕ) : ℚ) / 3 ^ 16 := by
    have hA : F (a + c) - 36 ≤ ((cA * 100 - 236196 : ℕ) : ℚ) / 3 ^ 8 := by
      rw [Nat.cast_sub hcA_ge]; push_cast; linarith
    have hB : F (b + c) - 36 ≤ ((cB * 100 - 236196 : ℕ) : ℚ) / 3 ^ 8 := by
      rw [Nat.cast_sub hcB_ge]; push_cast; linarith
    refine (mul_le_mul hA hB (by linarith) (by positivity)).trans_eq ?_
    push_cast; ring
  have h2g : 2 * gaps ≤ (4 * 32 - qA - qB - S) * 2 ^ 2 :=
    gaps_bound_common (sqrtFast_sq _) (by norm_num; omega) (by omega) hq_le hAc_lo hBc_lo
  have hg_le : gaps ≤ gUB := by dsimp [gUB]; omega
  have hchk_q :
      (((cA * 100 - 236196) * (cB * 100 - 236196) : ℕ) : ℚ) +
        383 * 7 ^ 7 * 3 ^ 9 + (gUB : ℚ) * 7 ^ 15 * 3 < 10 ^ 15 * 3 := by exact_mod_cast hchk
  have hg_q : (gaps : ℚ) ≤ (gUB : ℚ) := by exact_mod_cast hg_le
  have hdiv :
      (F (a + c) - 36) * (F (b + c) - 36) + 383 * (7 / 3 : ℚ) ^ 7 +
        (gaps : ℚ) * (7 / 3 : ℚ) ^ 15 ≤
        ((((cA * 100 - 236196) * (cB * 100 - 236196) : ℕ) : ℚ) +
          383 * 7 ^ 7 * 3 ^ 9 + (gUB : ℚ) * 7 ^ 15 * 3) / 3 ^ 16 := by
    have h1 : 383 * (7 / 3 : ℚ) ^ 7 = (383 * 7 ^ 7 * 3 ^ 9 : ℚ) / 3 ^ 16 := by norm_num
    have h2 : (gaps : ℚ) * (7 / 3 : ℚ) ^ 15 ≤ (gUB : ℚ) * 7 ^ 15 * 3 / 3 ^ 16 := by
      rw [show (7 / 3 : ℚ) ^ 15 = (7 : ℚ) ^ 15 * 3 / 3 ^ 16 by norm_num]
      have : (gaps : ℚ) * ((7 : ℚ) ^ 15 * 3 / 3 ^ 16) ≤
          (gUB : ℚ) * ((7 : ℚ) ^ 15 * 3 / 3 ^ 16) := by gcongr
      linarith
    linarith [hFprod, h1, h2]
  have hrhs : (10 ^ 15 * 3 : ℚ) / 3 ^ 16 = (10 / 3 : ℚ) ^ 15 := by norm_num
  linarith [hdiv, hchk_q, hrhs]

private theorem F_exact_d7 {x : ℕ} {F : ℕ → ℚ}
    (hF_mul : ∀ q m, F (q * 2 ^ m) = weight73 q * (10 / 3 : ℚ) ^ m) (hx : x < 256) :
    F x = (colexNum73 8 x : ℚ) / 3 ^ 8 := by
  have hmul0 := hF_mul x 0
  simp only [pow_zero, mul_one] at hmul0
  have hw := mul_weight73_eq_colexNum73
    (fun i hi ↦ bc_le_of_lt_pow_two (lt_of_lt_of_le hi (by change x ≤ 2 ^ 8; omega)))
  rw [hmul0]; field_simp [hw]; linarith

private theorem oddLarge_d7_rat_ordered {a b c gaps : ℕ} {F : ℕ → ℚ}
    (hF_mono : Monotone F)
    (hF_mul : ∀ q m, F (q * 2 ^ m) = weight73 q * (10 / 3 : ℚ) ^ m)
    (ha_lb : 128 < a + c) (_ha_ub : a + c < 252)
    (_hb_lb : 128 < b + c) (hb_ub : b + c < 252)
    (hab_le : a + c ≤ b + c)
    (hprod : 127 * 255 ≤ a * b)
    (hsum : a + b + c + gaps = 383)
    (hc : 16 ≤ c) :
    (F (a + c) - 36) * (F (b + c) - 36) + 383 * (7 / 3 : ℚ) ^ 7 +
      (gaps : ℚ) * (7 / 3 : ℚ) ^ 15 < (10 / 3 : ℚ) ^ 15 := by
  set uA := (a + c) / 4
  set uB := (b + c) / 4
  have huA_lo : 32 ≤ uA := by omega
  have huB_hi : uB < 63 := by omega
  have hu_le : uA ≤ uB := Nat.div_le_div_right hab_le
  set qA := uA - 32
  set qB := uB - 32
  have hq_le : qA ≤ qB := by omega
  have hqB_lt : qB < 31 := by omega
  have hAc_lo : (32 + qA) * 4 ≤ a + c := by omega
  have hAc_hi : a + c < (32 + qA + 1) * 4 := by omega
  have hBc_lo : (32 + qB) * 4 ≤ b + c := by omega
  have hBc_hi : b + c < (32 + qB + 1) * 4 := by omega
  have hB1 : boxB1D7 qA qB = true := by
    simp only [boxB1D7, decide_eq_true_eq]
    have ha : a < (33 + qA) * 4 := by omega
    have hb : b < (33 + qB) * 4 := by omega
    have hab : a * b < 16 * (33 + qA) * (33 + qB) := by
      calc
        a * b < (33 + qA) * 4 * ((33 + qB) * 4) := Nat.mul_lt_mul_of_lt_of_lt ha hb
        _ = 16 * (33 + qA) * (33 + qB) := by ring
    exact (by decide : 32385 = 127 * 255) ▸ (lt_of_le_of_lt hprod hab).le
  have hB2 : boxB2D7 qA qB = true := by
    simp only [boxB2D7, decide_eq_true_eq]
    have ha : a < (64 - qB) * 4 := by omega
    have hb : b < (64 - qA) * 4 := by omega
    have hab : a * b < 16 * (64 - qA) * (64 - qB) := by
      calc
        a * b < (64 - qB) * 4 * ((64 - qA) * 4) := Nat.mul_lt_mul_of_lt_of_lt ha hb
        _ = 16 * (64 - qA) * (64 - qB) := by ring
    exact (by decide : 32385 = 127 * 255) ▸ (lt_of_le_of_lt hprod hab).le
  have hcase := allPow2_spec 5 0 _
    (allPow2_spec 5 0 _ checkGrid5D7_eq_true qA (Nat.zero_le _) (by omega))
    qB (Nat.zero_le _) (by omega)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hq_le h,
    ite_eq_left_iff.mpr fun h ↦ absurd hqB_lt h] at hcase
  simp only [hB1, hB2, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hcase
  rcases hcase with hsum_ok | hsurv
  · simp only [boxSumD7, decide_eq_true_eq] at hsum_ok
    rw [treePrefix_seg6 (by omega), treePrefix_seg6 (by omega)] at hsum_ok
    exact oddLarge_d7_of_box hF_mono hF_mul hprod hsum hq_le hqB_lt hAc_lo hAc_hi hBc_lo hBc_hi
      hsum_ok
  · set ac := a + c
    set bc_ := b + c
    set rA := ac - (128 + 4 * qA)
    set rB := bc_ - (128 + 4 * qB)
    have hac_eq : 128 + 4 * qA + rA = ac := by omega
    have hbc_eq : 128 + 4 * qB + rB = bc_ := by omega
    have hc_le_ac : c ≤ ac := by omega
    have hc_sum : ac + bc_ ≤ 383 + c := by omega
    have hc_prod : 32385 ≤ (ac - c) * (bc_ - c) := by
      rw [show ac - c = a by omega, show bc_ - c = b by omega]; omega
    have hgaps_eq : gaps = 383 + c - ac - bc_ := by omega
    have hexact := checkExactD7_eq_true
    simp only [checkExactD7, Bool.and_eq_true] at hexact
    have hsurv_ok : checkSurvExactD7 seg8 qA qB = true := by
      simp only [isSurv5D7, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsurv
      rcases hsurv with (((⟨hqA, hqB⟩ | ⟨hqA, hqB⟩) | ⟨hqA, hqB⟩) | ⟨hqA, hqB⟩) | ⟨hqA, hqB⟩ <;>
        rw [hqA, hqB]
      · exact hexact.1.1.1.1
      · exact hexact.1.1.1.2
      · exact hexact.1.1.2
      · exact hexact.1.2
      · exact hexact.2
    have hbox := allPow2_spec 8 0 _
      (allPow2_spec 2 0 _
        (allPow2_spec 2 0 _ hsurv_ok rA (Nat.zero_le _) (by omega))
        rB (Nat.zero_le _) (by omega))
      c (Nat.zero_le _) (by change c < 256; omega)
    simp only [hac_eq, hbc_eq, Bool.and_eq_true, decide_eq_true_eq, hc, hc_le_ac, hc_sum, hc_prod,
      and_self, ↓reduceIte] at hbox
    rw [treePrefix_seg8 (by omega), treePrefix_seg8 (by omega)] at hbox
    set cA := colexNum73 8 ac
    set cB := colexNum73 8 bc_
    have hFA_eq := F_exact_d7 hF_mul (x := ac) (by omega)
    have hFB_eq := F_exact_d7 hF_mul (x := bc_) (by omega)
    have h36A := F_gt_36 hF_mono hF_mul (x := ac) (by omega)
    have h36B := F_gt_36 hF_mono hF_mul (x := bc_) (by omega)
    have hcA_ge : 236196 ≤ cA := by
      exact_mod_cast (by rw [hFA_eq] at h36A; linarith : (236196 : ℚ) < (cA : ℚ)).le
    have hcB_ge : 236196 ≤ cB := by
      exact_mod_cast (by rw [hFB_eq] at h36B; linarith : (236196 : ℚ) < (cB : ℚ)).le
    have hbox_q :
        (((cA - 236196) * (cB - 236196) + 383 * 7 ^ 7 * 3 ^ 9 +
          gaps * 7 ^ 15 * 3 : ℕ) : ℚ) < 10 ^ 15 * 3 := by
      rw [hgaps_eq]; exact_mod_cast hbox
    have hLHS_eq :
        (F ac - 36) * (F bc_ - 36) + 383 * (7 / 3 : ℚ) ^ 7 + (gaps : ℚ) * (7 / 3 : ℚ) ^ 15 =
          (((cA - 236196) * (cB - 236196) + 383 * 7 ^ 7 * 3 ^ 9 +
            gaps * 7 ^ 15 * 3 : ℕ) : ℚ) / 3 ^ 16 := by
      rw [hFA_eq, hFB_eq, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
        Nat.cast_sub hcA_ge, Nat.cast_sub hcB_ge]
      push_cast; ring
    have hrhs : (10 ^ 15 * 3 : ℚ) / 3 ^ 16 = (10 / 3 : ℚ) ^ 15 := by norm_num
    rw [hLHS_eq, ← hrhs]
    exact div_lt_div_of_pos_right hbox_q (by positivity)

/-- Exact colex-weight inequality for $d = 7$ and $16 \le c$. -/
theorem oddLarge_d7_rat {a b c gaps : ℕ} {F : ℕ → ℚ}
    (hF_mono : Monotone F)
    (hF_mul :
      ∀ q m, F (q * 2 ^ m) = (∑ i ∈ Finset.range q, (7 / 3 : ℚ) ^ bc i) * (10 / 3 : ℚ) ^ m)
    (ha_lb : 128 < a + c) (ha_ub : a + c < 252)
    (hb_lb : 128 < b + c) (hb_ub : b + c < 252)
    (hprod : 127 * 255 ≤ a * b)
    (hsum : a + b + c + gaps = 383)
    (hc : 16 ≤ c) :
    (F (a + c) - 36) * (F (b + c) - 36) + 383 * (7 / 3 : ℚ) ^ 7 +
      (gaps : ℚ) * (7 / 3 : ℚ) ^ 15 < (10 / 3 : ℚ) ^ 15 := by
  have hF_mul' : ∀ q m, F (q * 2 ^ m) = weight73 q * (10 / 3 : ℚ) ^ m := hF_mul
  rcases le_total (a + c) (b + c) with hab | hba
  · exact oddLarge_d7_rat_ordered hF_mono hF_mul' ha_lb ha_ub hb_lb hb_ub hab hprod hsum hc
  · have h := oddLarge_d7_rat_ordered hF_mono hF_mul' hb_lb hb_ub ha_lb ha_ub hba
      (by rw [mul_comm b a]; exact hprod) (by rw [add_comm b a]; exact hsum) hc
    simpa [mul_comm] using h

end OddLargeD7

end Papers.arxiv_2307_03531
