module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "A Note On The Cross-Sperner
   Families", arXiv:2307.03531, https://arxiv.org/abs/2307.03531. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03531.OddLargeArith

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Coatom and Remaining Arithmetic Bounds for Odd $n$

Remaining rational and natural-number inequalities for the odd-$n$ coatom and boundary cases in
`Papers.arxiv_2307_03531`:
* `oddLarge_d6_rat`: colex-weight inequality for $d = 6$ and $c \ge 7$.
* `oddLarge_d7_c7_15_rat`: colex-weight inequality for $d = 7$ and $7 \le c \le 15$.
* `oddLarge_d8_tail_rat`: exact tail colex-weight inequality for $d = 8$ and $504 \le a + c < 512$.
* `oddLarge_subpart1_m2_3_rat`: analytic tail bound for $d \ge 9$ and $2 \le m \le 3$.

## Source correspondence

* Section 2, Lemma 2.4 (`main.tex`, lines 200–207): remaining small-$d$,
  boundary, and small-$m$ arithmetic estimates for the odd-$n$ case.
-/

public section

open Finset

namespace Papers.arxiv_2307_03531

section ColexHelpers

private theorem bc_le_of_lt_pow_two : ∀ {n i : ℕ}, i < 2 ^ n → bc i ≤ n := by
  intro n
  induction n with
  | zero => intro i hi; cases i <;> [simp; omega]
  | succ n ih =>
    intro i hi
    cases i with
    | zero => simp
    | succ j =>
      have hdiv : (j + 1) / 2 < 2 ^ n := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ] using hi
      have h1 := ih hdiv; have h2 : (j + 1) % 2 ≤ 1 := by omega
      rw [bc_succ]; omega

private def colexNum73 (Kpow q : ℕ) : ℕ :=
  ∑ k ∈ Finset.range q, 7 ^ bc k * 3 ^ (Kpow - bc k)

private theorem mul_weight73_eq_colexNum73 {Kpow q : ℕ} (hq : ∀ k < q, bc k ≤ Kpow) :
    (3 : ℚ) ^ Kpow * weight73 q = (colexNum73 Kpow q : ℚ) := by
  rw [weight73_apply, colexNum73, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsub : Kpow = bc k + (Kpow - bc k) :=
    (Nat.add_sub_of_le (hq k (Finset.mem_range.mp hk))).symm
  push_cast; conv_lhs => rw [hsub, pow_add]
  field_simp; rw [← mul_pow]; norm_num

private def bcFast : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n % 2 + bcFast fuel (n / 2)

private theorem bcFast_eq : ∀ {fuel n : ℕ}, n < 2 ^ fuel → bcFast fuel n = bc n := by
  intro fuel
  induction fuel with
  | zero => intro n hn; cases n <;> [simp [bcFast]; omega]
  | succ fuel ih =>
    intro n hn
    cases n with
    | zero => simp [bcFast]
    | succ m =>
      have hdiv : (m + 1) / 2 < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ] using hn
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
    obtain ⟨hL1, hL2⟩ := ih k (le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hk)
    obtain ⟨hR1, hR2⟩ := ih (k + 2 ^ d) (by rw [add_assoc]; exact hk)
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
      · rw [hL1, hR2 (q - 2 ^ d) (by omega), ← colexSeg_add]; congr 1; omega

private def seg6 : SegTree := buildSegTree 6 6 6 0
private def seg7 : SegTree := buildSegTree 7 7 7 0
private def seg9 : SegTree := buildSegTree 9 9 9 0

private theorem treePrefix_seg6 {q : ℕ} (hq : q ≤ 64) : treePrefix 6 seg6 q = colexNum73 6 q := by
  simpa [seg6, colexSeg, colexNum73] using (buildSegTree_spec 6 6 6 0 (by decide)).2 q hq

private theorem treePrefix_seg7 {q : ℕ} (hq : q ≤ 128) : treePrefix 7 seg7 q = colexNum73 7 q := by
  simpa [seg7, colexSeg, colexNum73] using (buildSegTree_spec 7 7 7 0 (by decide)).2 q hq

private theorem treePrefix_seg9 {q : ℕ} (hq : q ≤ 512) : treePrefix 9 seg9 q = colexNum73 9 q := by
  simpa [seg9, colexSeg, colexNum73] using (buildSegTree_spec 9 9 9 0 (by decide)).2 q hq

private def sqrtSearch (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi + 1) / 2
    if mid * mid ≤ n then sqrtSearch n fuel mid hi else sqrtSearch n fuel lo (mid - 1)

private def sqrtFast (n : ℕ) : ℕ := sqrtSearch n 10 0 512

private theorem sqrtSearch_sq (n : ℕ) :
    ∀ fuel lo hi, lo * lo ≤ n → (sqrtSearch n fuel lo hi) ^ 2 ≤ n := by
  intro fuel; induction fuel with
  | zero => intro lo hi hlo; simpa [sqrtSearch, sq] using hlo
  | succ fuel ih =>
    intro lo hi hlo; dsimp [sqrtSearch]; split_ifs with hmid
    · exact ih _ hi hmid
    · exact ih lo _ hlo

private theorem sqrtFast_sq (n : ℕ) : (sqrtFast n) ^ 2 ≤ n :=
  sqrtSearch_sq n 10 0 512 (by omega)

private def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, p => p lo
  | d + 1, lo, p => allPow2 d lo p && allPow2 d (lo + 2 ^ d) p

private theorem allPow2_spec :
    ∀ d lo p, allPow2 d lo p = true → ∀ x, lo ≤ x → x < lo + 2 ^ d → p x = true := by
  intro d; induction d with
  | zero =>
    intro lo p h x hx1 hx2
    obtain rfl : x = lo := by rw [pow_zero] at hx2; omega
    exact h
  | succ d ih =>
    intro lo p h x hx1 hx2; simp only [allPow2, Bool.and_eq_true] at h
    by_cases hlt : x < lo + 2 ^ d
    · exact ih lo p h.1 x hx1 hlt
    · have hpow : lo + 2 ^ (d + 1) = (lo + 2 ^ d) + 2 ^ d := by rw [pow_succ]; omega
      exact ih (lo + 2 ^ d) p h.2 x (by omega) (by omega)

private theorem F_ub_box {x q k m : ℕ} {F : ℕ → ℚ}
    (hF_mono : Monotone F) (hF_mul : ∀ r s, F (r * 2 ^ s) = weight73 r * (10 / 3 : ℚ) ^ s)
    (hq_lt : q ≤ 2 ^ (k + 1)) (hx_le : x ≤ q * 2 ^ m) :
    F x ≤ (colexNum73 (k + 1) q : ℚ) / (3 : ℚ) ^ (k + 1) * (10 / 3 : ℚ) ^ m := by
  have h1 : F x ≤ F (q * 2 ^ m) := hF_mono hx_le
  have h2 := mul_weight73_eq_colexNum73
    (fun i hi ↦ bc_le_of_lt_pow_two (lt_of_lt_of_le hi hq_lt))
  rw [hF_mul] at h1
  have h3 : weight73 q = (colexNum73 (k + 1) q : ℚ) / (3 : ℚ) ^ (k + 1) := by
    field_simp [h2]; linarith
  rw [h3] at h1; exact h1

private theorem F_exact {x K : ℕ} {F : ℕ → ℚ}
    (hF_mul : ∀ q m, F (q * 2 ^ m) = weight73 q * (10 / 3 : ℚ) ^ m) (hx : x ≤ 2 ^ K) :
    F x = (colexNum73 K x : ℚ) / 3 ^ K := by
  have hmul0 := hF_mul x 0; simp only [pow_zero, mul_one] at hmul0
  have hw := mul_weight73_eq_colexNum73 (fun i hi ↦ bc_le_of_lt_pow_two (lt_of_lt_of_le hi hx))
  rw [hmul0]; field_simp [hw]; linarith

private theorem F_gt_15_of_pow2 {x d : ℕ} {F : ℕ → ℚ}
    (hd6 : 6 ≤ d) (hF_mono : Monotone F)
    (hF_mul : ∀ q m, F (q * 2 ^ m) = weight73 q * (10 / 3 : ℚ) ^ m) (hx : 2 ^ d ≤ x) :
    15 < F x := by
  have hFd : (10 / 3 : ℚ) ^ d = F (2 ^ d) := by have := hF_mul 1 d; simpa using this.symm
  have h15 : (15 : ℚ) < (10 / 3 : ℚ) ^ d :=
    (by norm_num : (15 : ℚ) < (10 / 3 : ℚ) ^ 6).trans_le (pow_le_pow_right₀ (by norm_num) hd6)
  exact lt_of_lt_of_le (h15.trans_eq hFd) (hF_mono hx)

private theorem sqrt_lt_gap_diff {a b T A0 B0 M W dQ : ℕ}
    (hAB : A0 ≤ B0) (hBT : B0 ≤ T) (hTa : a ≤ T - B0) (hTb : b ≤ T - A0)
    (hlow : M ^ 2 * W < 4 * (a * b)) (hBA : B0 - A0 = M * dQ) :
    M * sqrtFast (W + dQ ^ 2) < 2 * T - (A0 + B0) := by
  set S := sqrtFast (W + dQ ^ 2)
  have hab_le : a * b ≤ (T - A0) * (T - B0) :=
    (Nat.mul_le_mul hTa hTb).trans_eq (Nat.mul_comm _ _)
  have hAT : A0 ≤ T := hAB.trans hBT
  have hsum : A0 + B0 ≤ 2 * T := by omega
  have hsq : 4 * (T - A0) * (T - B0) + (B0 - A0) ^ 2 = (2 * T - (A0 + B0)) ^ 2 := by
    zify [hAB, hBT, hAT, hsum]; ring
  have hS_sq : S ^ 2 ≤ W + dQ ^ 2 := sqrtFast_sq _
  have hlt : (M * S) ^ 2 < (2 * T - (A0 + B0)) ^ 2 := by nlinarith
  by_contra hle; push Not at hle; have := Nat.pow_le_pow_left hle 2; omega

private theorem oddLarge_d67_of_box {a b c gaps qA qB gUB d Ttot : ℕ} {F : ℕ → ℚ}
    (hd5 : 5 ≤ d) (hF_mono : Monotone F)
    (hF_mul : ∀ q m, F (q * 2 ^ m) = weight73 q * (10 / 3 : ℚ) ^ m)
    (hFA_ge : 15 < F (a + c)) (hFB_ge : 15 < F (b + c)) (hqA : 33 + qA ≤ 64)
    (hqB : 33 + qB ≤ 64) (hAc_hi : a + c ≤ (33 + qA) * 2 ^ (d - 5))
    (hBc_hi : b + c ≤ (33 + qB) * 2 ^ (d - 5)) (hg_le : gaps ≤ gUB)
    (hchk :
      (colexNum73 6 (33 + qA) * 10 ^ (d - 5) - 15 * 3 ^ (d + 1)) *
        (colexNum73 6 (33 + qB) * 10 ^ (d - 5) - 15 * 3 ^ (d + 1)) +
        Ttot * 7 ^ d * 3 ^ (d + 2) + gUB * 7 ^ (2 * d + 1) * 3 < 10 ^ (2 * d + 1) * 3) :
    (F (a + c) - 15) * (F (b + c) - 15) + (Ttot : ℚ) * (7 / 3 : ℚ) ^ d +
      (gaps : ℚ) * (7 / 3 : ℚ) ^ (2 * d + 1) < (10 / 3 : ℚ) ^ (2 * d + 1) := by
  set cA := colexNum73 6 (33 + qA); set cB := colexNum73 6 (33 + qB)
  have hFA_ub : F (a + c) ≤ (cA : ℚ) * 10 ^ (d - 5) / 3 ^ (d + 1) := by
    have h := F_ub_box hF_mono hF_mul (x := a + c) (k := 5) (q := 33 + qA) (m := d - 5) hqA hAc_hi
    refine h.trans_eq ?_; rw [show d + 1 = 6 + (d - 5) by omega, pow_add, div_pow]; ring
  have hFB_ub : F (b + c) ≤ (cB : ℚ) * 10 ^ (d - 5) / 3 ^ (d + 1) := by
    have h := F_ub_box hF_mono hF_mul (x := b + c) (k := 5) (q := 33 + qB) (m := d - 5) hqB hBc_hi
    refine h.trans_eq ?_; rw [show d + 1 = 6 + (d - 5) by omega, pow_add, div_pow]; ring
  have h3pos : (0 : ℚ) < 3 ^ (d + 1) := by positivity
  have hcA_ge : 15 * 3 ^ (d + 1) ≤ cA * 10 ^ (d - 5) := by
    exact_mod_cast (by rw [← le_div_iff₀ h3pos]; exact hFA_ge.le.trans hFA_ub :
      (15 : ℚ) * 3 ^ (d + 1) ≤ (cA : ℚ) * 10 ^ (d - 5))
  have hcB_ge : 15 * 3 ^ (d + 1) ≤ cB * 10 ^ (d - 5) := by
    exact_mod_cast (by rw [← le_div_iff₀ h3pos]; exact hFB_ge.le.trans hFB_ub :
      (15 : ℚ) * 3 ^ (d + 1) ≤ (cB : ℚ) * 10 ^ (d - 5))
  have hFprod :
      (F (a + c) - 15) * (F (b + c) - 15) ≤
        (((cA * 10 ^ (d - 5) - 15 * 3 ^ (d + 1)) *
          (cB * 10 ^ (d - 5) - 15 * 3 ^ (d + 1)) : ℕ) : ℚ) / 3 ^ (2 * d + 2) := by
    have hA : F (a + c) - 15 ≤
        ((cA * 10 ^ (d - 5) - 15 * 3 ^ (d + 1) : ℕ) : ℚ) / 3 ^ (d + 1) := by
      rw [Nat.cast_sub hcA_ge]; push_cast
      rw [sub_div, mul_div_cancel_right₀ _ h3pos.ne']; linarith
    have hB : F (b + c) - 15 ≤
        ((cB * 10 ^ (d - 5) - 15 * 3 ^ (d + 1) : ℕ) : ℚ) / 3 ^ (d + 1) := by
      rw [Nat.cast_sub hcB_ge]; push_cast
      rw [sub_div, mul_div_cancel_right₀ _ h3pos.ne']; linarith
    refine (mul_le_mul hA hB (by linarith) (by positivity)).trans_eq ?_
    rw [Nat.cast_mul, div_mul_div_comm, ← pow_add, show (d + 1) + (d + 1) = 2 * d + 2 by omega]
  have h1 : (Ttot : ℚ) * (7 / 3 : ℚ) ^ d =
      ((Ttot * 7 ^ d * 3 ^ (d + 2) : ℕ) : ℚ) / 3 ^ (2 * d + 2) := by
    rw [div_pow]; push_cast; rw [show 2 * d + 2 = d + (d + 2) by omega, pow_add]; field_simp; ring
  have hg_q : (gaps : ℚ) ≤ (gUB : ℚ) := by exact_mod_cast hg_le
  have h2 : (gaps : ℚ) * (7 / 3 : ℚ) ^ (2 * d + 1) ≤
      ((gUB * 7 ^ (2 * d + 1) * 3 : ℕ) : ℚ) / 3 ^ (2 * d + 2) := by
    have hpow : (7 / 3 : ℚ) ^ (2 * d + 1) = (7 : ℚ) ^ (2 * d + 1) * 3 / 3 ^ (2 * d + 2) := by
      rw [div_pow, show 2 * d + 2 = (2 * d + 1) + 1 by omega, pow_succ]; field_simp; ring
    rw [hpow]; push_cast; exact (mul_le_mul_of_nonneg_right hg_q (by positivity)).trans_eq (by ring)
  have hchk_q :
      (((cA * 10 ^ (d - 5) - 15 * 3 ^ (d + 1)) * (cB * 10 ^ (d - 5) - 15 * 3 ^ (d + 1)) +
        Ttot * 7 ^ d * 3 ^ (d + 2) + gUB * 7 ^ (2 * d + 1) * 3 : ℕ) : ℚ) <
        ((10 ^ (2 * d + 1) * 3 : ℕ) : ℚ) := by exact_mod_cast hchk
  have hdiv :
      (F (a + c) - 15) * (F (b + c) - 15) + (Ttot : ℚ) * (7 / 3 : ℚ) ^ d +
        (gaps : ℚ) * (7 / 3 : ℚ) ^ (2 * d + 1) ≤
        (((cA * 10 ^ (d - 5) - 15 * 3 ^ (d + 1)) * (cB * 10 ^ (d - 5) - 15 * 3 ^ (d + 1)) +
          Ttot * 7 ^ d * 3 ^ (d + 2) + gUB * 7 ^ (2 * d + 1) * 3 : ℕ) : ℚ) / 3 ^ (2 * d + 2) := by
    rw [Nat.cast_add, Nat.cast_add, add_div, add_div]; linarith [hFprod, h1, h2]
  have hrhs : ((10 ^ (2 * d + 1) * 3 : ℕ) : ℚ) / 3 ^ (2 * d + 2) =
      (10 / 3 : ℚ) ^ (2 * d + 1) := by
    push_cast; rw [div_pow, show 2 * d + 2 = (2 * d + 1) + 1 by omega, pow_succ]; field_simp; ring
  rw [← hrhs]; exact hdiv.trans_lt (div_lt_div_of_pos_right hchk_q (by positivity))

end ColexHelpers

section OddLargeD6

private def boxB1D6 (qA qB : ℕ) : Bool := decide (8001 ≤ (58 + 2 * qA) * (58 + 2 * qB))
private def boxB2D6 (qA qB : ℕ) : Bool := decide (8001 ≤ (127 - 2 * qA) * (127 - 2 * qB))
private def boxGapD6 (qA qB : ℕ) : Bool := decide (qA + qB + sqrtFast (8000 + (qB - qA) ^ 2) ≤ 126)

private def boxSumD6 (t : SegTree) (qA qB : ℕ) : Bool :=
  let S := sqrtFast (8000 + (qB - qA) ^ 2)
  let cA := treePrefix 6 t (33 + qA); let cB := treePrefix 6 t (33 + qB)
  decide ((cA * 10 - 32805) * (cB * 10 - 32805) + 191 * 7 ^ 6 * 3 ^ 8 +
    (126 - qA - qB - S) * 7 ^ 13 * 3 < 10 ^ 13 * 3)

private def checkGrid5D6 : Bool :=
  let t := seg6
  allPow2 5 0 fun qA ↦ allPow2 5 0 fun qB ↦
    if qA ≤ qB then !(boxB1D6 qA qB) || !(boxB2D6 qA qB) || !(boxGapD6 qA qB) ||
      boxSumD6 t qA qB || (qA == 15 && qB == 22)
    else true

private theorem checkGrid5D6_eq_true : checkGrid5D6 = true := by decide

private def checkExactD6 : Bool :=
  let t := seg7
  allPow2 1 0 fun rA ↦ allPow2 1 0 fun rB ↦
    let ac := 94 + rA; let bc_ := 108 + rB
    let base := (treePrefix 7 t ac - 32805) * (treePrefix 7 t bc_ - 32805) + 191 * 7 ^ 6 * 3 ^ 8
    allPow2 7 0 fun c ↦
      if 7 ≤ c && c ≤ ac && ac + bc_ ≤ 191 + c && 8001 ≤ (ac - c) * (bc_ - c) then
        decide (base + (191 + c - ac - bc_) * 7 ^ 13 * 3 < 10 ^ 13 * 3)
      else true

private theorem checkExactD6_eq_true : checkExactD6 = true := by decide

private theorem oddLarge_d6_rat_ordered {a b c gaps : ℕ} {F : ℕ → ℚ}
    (hF_mono : Monotone F) (hF_mul : ∀ q m, F (q * 2 ^ m) = weight73 q * (10 / 3 : ℚ) ^ m)
    (hc : 7 ≤ c) (ha_lb : 64 < a + c) (_ha_ub : a + c < 128)
    (_hb_lb : 64 < b + c) (hb_ub : b + c < 128) (hab_le : a + c ≤ b + c)
    (hprod : 63 * 127 ≤ a * b) (hsum : a + b + c + gaps = 191) :
    (F (a + c) - 15) * (F (b + c) - 15) + 191 * (7 / 3 : ℚ) ^ 6 +
      (gaps : ℚ) * (7 / 3 : ℚ) ^ 13 < (10 / 3 : ℚ) ^ 13 := by
  set uA := (a + c) / 2; set uB := (b + c) / 2
  have ⟨huA_lo, huB_hi⟩ : 32 ≤ uA ∧ uB < 64 := by omega
  have hu_le : uA ≤ uB := Nat.div_le_div_right hab_le
  set qA := uA - 32; set qB := uB - 32
  have ⟨hq_le, hqB_lt⟩ : qA ≤ qB ∧ qB < 32 := by omega
  have ⟨hAc_lo, hBc_lo⟩ : (32 + qA) * 2 ≤ a + c ∧ (32 + qB) * 2 ≤ b + c := by omega
  have hS := sqrt_lt_gap_diff (a := a) (b := b) (T := a + b + c)
    (A0 := (32 + qA) * 2) (B0 := (32 + qB) * 2) (M := 2) (W := 8000) (dQ := qB - qA)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hgap_le : qA + qB + sqrtFast (8000 + (qB - qA) ^ 2) ≤ 126 ∧
      gaps ≤ 126 - qA - qB - sqrtFast (8000 + (qB - qA) ^ 2) := by omega
  have hB1 : boxB1D6 qA qB = true := by
    simp only [boxB1D6, decide_eq_true_eq]
    have hab : a * b ≤ (58 + 2 * qA) * (58 + 2 * qB) := Nat.mul_le_mul (by omega) (by omega)
    exact (by decide : 8001 = 63 * 127) ▸ hprod.trans hab
  have hB2 : boxB2D6 qA qB = true := by
    simp only [boxB2D6, decide_eq_true_eq]
    have hab : a * b ≤ (127 - 2 * qA) * (127 - 2 * qB) :=
      (Nat.mul_le_mul (by omega) (by omega)).trans_eq (Nat.mul_comm _ _)
    exact (by decide : 8001 = 63 * 127) ▸ hprod.trans hab
  have hGap : boxGapD6 qA qB = true := by simp only [boxGapD6, decide_eq_true_eq]; exact hgap_le.1
  have hcase := allPow2_spec 5 0 _ (allPow2_spec 5 0 _ checkGrid5D6_eq_true qA (Nat.zero_le _)
    (by omega)) qB (Nat.zero_le _) (by omega)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hq_le h] at hcase
  simp only [hB1, hB2, hGap, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hcase
  rcases hcase with hsum_ok | hsurv
  · simp only [boxSumD6, decide_eq_true_eq] at hsum_ok
    rw [treePrefix_seg6 (by omega), treePrefix_seg6 (by omega)] at hsum_ok
    have hFA := F_gt_15_of_pow2 (x := a + c) (d := 6) (by decide) hF_mono hF_mul (by omega)
    have hFB := F_gt_15_of_pow2 (x := b + c) (d := 6) (by decide) hF_mono hF_mul (by omega)
    have hchk :
        (colexNum73 6 (33 + qA) * 10 ^ (6 - 5) - 15 * 3 ^ (6 + 1)) *
          (colexNum73 6 (33 + qB) * 10 ^ (6 - 5) - 15 * 3 ^ (6 + 1)) +
          191 * 7 ^ 6 * 3 ^ (6 + 2) +
          (126 - qA - qB - sqrtFast (8000 + (qB - qA) ^ 2)) * 7 ^ (2 * 6 + 1) * 3 <
          10 ^ (2 * 6 + 1) * 3 := by simpa using hsum_ok
    simpa using oddLarge_d67_of_box (d := 6) (by decide) hF_mono hF_mul hFA hFB
      (by omega) (by omega) (by change a + c ≤ (33 + qA) * 2 ^ 1; omega)
      (by change b + c ≤ (33 + qB) * 2 ^ 1; omega) hgap_le.2 hchk
  · simp only [Bool.and_eq_true, beq_iff_eq] at hsurv
    obtain ⟨hqA_eq, hqB_eq⟩ := hsurv
    set ac := a + c; set bc_ := b + c; set rA := ac - 94; set rB := bc_ - 108
    have ⟨hac_eq, hbc_eq⟩ : 94 + rA = ac ∧ 108 + rB = bc_ := by omega
    have ⟨hc_le_ac, hc_sum⟩ : c ≤ ac ∧ ac + bc_ ≤ 191 + c := by omega
    have hc_prod : 8001 ≤ (ac - c) * (bc_ - c) := by
      rw [show ac - c = a by omega, show bc_ - c = b by omega]; omega
    have hgaps_eq : gaps = 191 + c - ac - bc_ := by omega
    have hbox := allPow2_spec 7 0 _ (allPow2_spec 1 0 _
      (allPow2_spec 1 0 _ checkExactD6_eq_true rA (Nat.zero_le _) (by omega))
      rB (Nat.zero_le _) (by omega)) c (Nat.zero_le _) (by change c < 128; omega)
    simp only [hac_eq, hbc_eq, Bool.and_eq_true, decide_eq_true_eq, hc, hc_le_ac, hc_sum, hc_prod,
      and_self, ↓reduceIte] at hbox
    rw [treePrefix_seg7 (by omega), treePrefix_seg7 (by omega)] at hbox
    set cA := colexNum73 7 ac; set cB := colexNum73 7 bc_
    have hFA_eq := F_exact hF_mul (x := ac) (K := 7) (by change ac ≤ 128; omega)
    have hFB_eq := F_exact hF_mul (x := bc_) (K := 7) (by change bc_ ≤ 128; omega)
    have h15A := F_gt_15_of_pow2 (x := ac) (d := 6) (by decide) hF_mono hF_mul (by omega)
    have h15B := F_gt_15_of_pow2 (x := bc_) (d := 6) (by decide) hF_mono hF_mul (by omega)
    have hcA_ge : 32805 ≤ cA := by
      exact_mod_cast (by rw [hFA_eq] at h15A; linarith : (32805 : ℚ) < (cA : ℚ)).le
    have hcB_ge : 32805 ≤ cB := by
      exact_mod_cast (by rw [hFB_eq] at h15B; linarith : (32805 : ℚ) < (cB : ℚ)).le
    have hbox_q : (((cA - 32805) * (cB - 32805) + 191 * 7 ^ 6 * 3 ^ 8 +
        gaps * 7 ^ 13 * 3 : ℕ) : ℚ) < 10 ^ 13 * 3 := by rw [hgaps_eq]; exact_mod_cast hbox
    have hLHS_eq :
        (F ac - 15) * (F bc_ - 15) + 191 * (7 / 3 : ℚ) ^ 6 + (gaps : ℚ) * (7 / 3 : ℚ) ^ 13 =
          (((cA - 32805) * (cB - 32805) + 191 * 7 ^ 6 * 3 ^ 8 +
            gaps * 7 ^ 13 * 3 : ℕ) : ℚ) / 3 ^ 14 := by
      rw [hFA_eq, hFB_eq, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
        Nat.cast_sub hcA_ge, Nat.cast_sub hcB_ge]; push_cast; ring
    have hrhs : (10 ^ 13 * 3 : ℚ) / 3 ^ 14 = (10 / 3 : ℚ) ^ 13 := by norm_num
    rw [hLHS_eq, ← hrhs]; exact div_lt_div_of_pos_right hbox_q (by positivity)

/-- Colex-weight arithmetic inequality for $d = 6$ ($n = 13$) and $c \ge 7$. -/
theorem oddLarge_d6_rat {a b c gaps : ℕ} {F : ℕ → ℚ}
    (hF_mono : Monotone F) (hF_mul : ∀ q m, F (q * 2 ^ m) = weight73 q * (10 / 3 : ℚ) ^ m)
    (hc : 7 ≤ c) (ha_lb : 64 < a + c) (ha_ub : a + c < 128)
    (hb_lb : 64 < b + c) (hb_ub : b + c < 128)
    (hprod : 63 * 127 ≤ a * b) (hsum : a + b + c + gaps = 191) :
    (F (a + c) - 15) * (F (b + c) - 15) + 191 * (7 / 3 : ℚ) ^ 6 +
      (gaps : ℚ) * (7 / 3 : ℚ) ^ 13 < (10 / 3 : ℚ) ^ 13 := by
  rcases le_total (a + c) (b + c) with hab | hba
  · exact oddLarge_d6_rat_ordered hF_mono hF_mul hc ha_lb ha_ub hb_lb hb_ub hab hprod hsum
  · have h := oddLarge_d6_rat_ordered hF_mono hF_mul hc hb_lb hb_ub ha_lb ha_ub hba
      (by rw [mul_comm b a]; exact hprod) (by rw [add_comm b a]; exact hsum)
    simpa [mul_comm] using h

end OddLargeD6

section OddLargeD7Le15

private def boxB1D7Le15 (qA qB : ℕ) : Bool := decide (32385 ≤ (124 + 4 * qA) * (124 + 4 * qB))

private def boxSumD7Le15 (t : SegTree) (qA qB : ℕ) : Bool :=
  let S := sqrtFast (8096 + (qB - qA) ^ 2)
  let cA := treePrefix 6 t (33 + qA); let cB := treePrefix 6 t (33 + qB)
  decide ((cA * 100 - 98415) * (cB * 100 - 98415) + 383 * 7 ^ 7 * 3 ^ 9 +
    2 * (128 - qA - qB - S) * 7 ^ 15 * 3 < 10 ^ 15 * 3)

private def checkGrid5D7Le15 : Bool :=
  let t := seg6
  allPow2 5 0 fun qA ↦ allPow2 5 0 fun qB ↦
    if qA ≤ qB then if qB < 31 then if qA + qB ≤ 35 then
      !(boxB1D7Le15 qA qB) || boxSumD7Le15 t qA qB else true else true else true

private theorem checkGrid5D7Le15_eq_true : checkGrid5D7Le15 = true := by decide

private theorem oddLarge_d7_c7_15_rat_ordered {a b c gaps : ℕ} {F : ℕ → ℚ}
    (hF_mono : Monotone F) (hF_mul : ∀ q m, F (q * 2 ^ m) = weight73 q * (10 / 3 : ℚ) ^ m)
    (hc_lo : 7 ≤ c) (hc_hi : c ≤ 15) (ha_lb : 128 < a + c) (_ha_ub : a + c < 252)
    (_hb_lb : 128 < b + c) (hb_ub : b + c < 252) (hab_le : a + c ≤ b + c)
    (hprod : 127 * 255 ≤ a * b) (hsum : a + b + c + gaps = 383) :
    (F (a + c) - 15) * (F (b + c) - 15) + 383 * (7 / 3 : ℚ) ^ 7 +
      (gaps : ℚ) * (7 / 3 : ℚ) ^ 15 < (10 / 3 : ℚ) ^ 15 := by
  set uA := (a + c) / 4; set uB := (b + c) / 4
  have ⟨huA_lo, huB_hi⟩ : 32 ≤ uA ∧ uB < 63 := by omega
  have hu_le : uA ≤ uB := Nat.div_le_div_right hab_le
  set qA := uA - 32; set qB := uB - 32
  have ⟨hq_le, hqB_lt, hq_sum⟩ : qA ≤ qB ∧ qB < 31 ∧ qA + qB ≤ 35 := by omega
  have ⟨hAc_lo, hBc_lo⟩ : (32 + qA) * 4 ≤ a + c ∧ (32 + qB) * 4 ≤ b + c := by omega
  have hS := sqrt_lt_gap_diff (a := a) (b := b) (T := a + b + c)
    (A0 := (32 + qA) * 4) (B0 := (32 + qB) * 4) (M := 4) (W := 8096) (dQ := qB - qA)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hg : gaps ≤ 2 * (128 - qA - qB - sqrtFast (8096 + (qB - qA) ^ 2)) := by omega
  have hB1 : boxB1D7Le15 qA qB = true := by
    simp only [boxB1D7Le15, decide_eq_true_eq]
    have hab : a * b ≤ (124 + 4 * qA) * (124 + 4 * qB) := Nat.mul_le_mul (by omega) (by omega)
    exact (by decide : 32385 = 127 * 255) ▸ hprod.trans hab
  have hcase := allPow2_spec 5 0 _
    (allPow2_spec 5 0 _ checkGrid5D7Le15_eq_true qA (Nat.zero_le _) (by omega))
    qB (Nat.zero_le _) (by omega)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hq_le h,
    ite_eq_left_iff.mpr fun h ↦ absurd hqB_lt h,
    ite_eq_left_iff.mpr fun h ↦ absurd hq_sum h] at hcase
  simp only [hB1, Bool.not_true, Bool.false_or, boxSumD7Le15, decide_eq_true_eq] at hcase
  rw [treePrefix_seg6 (by omega), treePrefix_seg6 (by omega)] at hcase
  have hFA := F_gt_15_of_pow2 (x := a + c) (d := 7) (by decide) hF_mono hF_mul (by omega)
  have hFB := F_gt_15_of_pow2 (x := b + c) (d := 7) (by decide) hF_mono hF_mul (by omega)
  have hchk :
      (colexNum73 6 (33 + qA) * 10 ^ (7 - 5) - 15 * 3 ^ (7 + 1)) *
        (colexNum73 6 (33 + qB) * 10 ^ (7 - 5) - 15 * 3 ^ (7 + 1)) +
        383 * 7 ^ 7 * 3 ^ (7 + 2) +
        2 * (128 - qA - qB - sqrtFast (8096 + (qB - qA) ^ 2)) * 7 ^ (2 * 7 + 1) * 3 <
        10 ^ (2 * 7 + 1) * 3 := by simpa using hcase
  simpa using oddLarge_d67_of_box (d := 7) (by decide) hF_mono hF_mul hFA hFB
    (by omega) (by omega) (by change a + c ≤ (33 + qA) * 2 ^ 2; omega)
    (by change b + c ≤ (33 + qB) * 2 ^ 2; omega) hg hchk

/-- Colex-weight arithmetic inequality for $d = 7$ ($n = 15$) and $7 \le c \le 15$. -/
theorem oddLarge_d7_c7_15_rat {a b c gaps : ℕ} {F : ℕ → ℚ}
    (hF_mono : Monotone F) (hF_mul : ∀ q m, F (q * 2 ^ m) = weight73 q * (10 / 3 : ℚ) ^ m)
    (hc_lo : 7 ≤ c) (hc_hi : c ≤ 15) (ha_lb : 128 < a + c) (ha_ub : a + c < 252)
    (hb_lb : 128 < b + c) (hb_ub : b + c < 252)
    (hprod : 127 * 255 ≤ a * b) (hsum : a + b + c + gaps = 383) :
    (F (a + c) - 15) * (F (b + c) - 15) + 383 * (7 / 3 : ℚ) ^ 7 +
      (gaps : ℚ) * (7 / 3 : ℚ) ^ 15 < (10 / 3 : ℚ) ^ 15 := by
  rcases le_total (a + c) (b + c) with hab | hba
  · exact oddLarge_d7_c7_15_rat_ordered hF_mono hF_mul hc_lo hc_hi
      ha_lb ha_ub hb_lb hb_ub hab hprod hsum
  · have h := oddLarge_d7_c7_15_rat_ordered hF_mono hF_mul hc_lo hc_hi
      hb_lb hb_ub ha_lb ha_ub hba (by rw [mul_comm b a]; exact hprod)
      (by rw [add_comm b a]; exact hsum)
    simpa [mul_comm] using h

end OddLargeD7Le15

section OddLargeD8Tail

private theorem checkTail_505_271 :
    treePrefix 9 seg9 505 * treePrefix 9 seg9 271 + 767 * 7 ^ 8 * 3 ^ 10 < 10 ^ 17 * 3 := by
  decide

/-- Exact tail colex-weight inequality for $d = 8$ ($n = 17$) and $504 \le a + c < 512$. -/
theorem oddLarge_d8_tail_rat {a b c gaps : ℕ} {F : ℕ → ℚ}
    (hF_mono : Monotone F) (hF_mul : ∀ q m, F (q * 2 ^ m) = weight73 q * (10 / 3 : ℚ) ^ m)
    (hc_lo : 7 ≤ c) (hc_hi : c ≤ 17) (ha_lb : 504 ≤ a + c) (ha_ub : a + c < 512)
    (hb_lb : 256 < b + c) (hprod : 255 * 511 ≤ a * b) (hsum : a + b + c + gaps = 767) :
    F (a + c) * F (b + c) + 767 * (7 / 3 : ℚ) ^ 8 +
      (gaps : ℚ) * (7 / 3 : ℚ) ^ 17 < (10 / 3 : ℚ) ^ 17 := by
  have hac_le : a + c ≤ 505 := by
    by_contra h
    have hac506 : 506 ≤ a + c := by omega
    have ha_le : a ≤ a + c - 7 := by omega
    have hb_le : b ≤ 767 - (a + c) := by omega
    have h1 : 0 ≤ (a + c - 506) * (a + c - 268) := Nat.zero_le _
    nlinarith
  have hbc_le : b + c ≤ 271 := by
    rcases (by omega : a + c = 504 ∨ a + c = 505) with hac | hac
    · have hc8 : c ≤ 8 := by
        by_contra hc; have := Nat.mul_le_mul (by omega : a ≤ 495) (by omega : b ≤ 263); omega
      omega
    · have hc8 : c ≤ 8 := by
        by_contra hc; have := Nat.mul_le_mul (by omega : a ≤ 496) (by omega : b ≤ 262); omega
      omega
  have hg_zero : gaps = 0 := by
    by_contra hg
    rcases (by omega : a + c = 504 ∨ a + c = 505) with hac | hac
    · have := Nat.mul_le_mul (by omega : a ≤ 497) (by omega : b ≤ 262); omega
    · have := Nat.mul_le_mul (by omega : a ≤ 498) (by omega : b ≤ 261); omega
  have hF0 : 0 ≤ F 0 := by have h := hF_mul 0 0; simpa using h.symm.le
  have hprod_F : F (a + c) * F (b + c) ≤ F 505 * F 271 :=
    mul_le_mul (hF_mono hac_le) (hF_mono hbc_le)
      (hF0.trans (hF_mono (Nat.le_trans (Nat.zero_le _) hb_lb.le)))
      (hF0.trans (hF_mono (Nat.zero_le _)))
  have hchk := checkTail_505_271
  rw [treePrefix_seg9 (by decide), treePrefix_seg9 (by decide)] at hchk
  have hchk_q :
      ((colexNum73 9 505 : ℚ) * (colexNum73 9 271 : ℚ) + 767 * 7 ^ 8 * 3 ^ 10) < 10 ^ 17 * 3 := by
    exact_mod_cast hchk
  have hFA := F_exact hF_mul (x := 505) (K := 9) (by decide)
  have hFB := F_exact hF_mul (x := 271) (K := 9) (by decide)
  have hLHS : F 505 * F 271 + 767 * (7 / 3 : ℚ) ^ 8 =
      ((colexNum73 9 505 : ℚ) * (colexNum73 9 271 : ℚ) + 767 * 7 ^ 8 * 3 ^ 10) / 3 ^ 18 := by
    rw [hFA, hFB]; ring
  have hrhs : (10 ^ 17 * 3 : ℚ) / 3 ^ 18 = (10 / 3 : ℚ) ^ 17 := by norm_num
  have hbound : F 505 * F 271 + 767 * (7 / 3 : ℚ) ^ 8 < (10 / 3 : ℚ) ^ 17 := by
    rw [hLHS, ← hrhs]; exact div_lt_div_of_pos_right hchk_q (by positivity)
  rw [hg_zero]; simp only [Nat.cast_zero, zero_mul, add_zero]; linarith

end OddLargeD8Tail

section Subpart1M23

/-- Analytic tail estimate for $d \ge 9$, $2 \le m \le 3$, and $2^m \le s < 2^{m+1}$. -/
theorem oddLarge_subpart1_m2_3_rat {d m s : ℕ} (hd : 9 ≤ d) (hm2 : 2 ≤ m) (hm3 : m ≤ 3)
    (_hs1 : 2 ^ m ≤ s) (hs2 : s < 2 ^ (m + 1)) :
    ((10 / 3 : ℚ) ^ d + (7 / 3 : ℚ) * (10 / 3 : ℚ) ^ (m + 2)) *
      ((10 / 3 : ℚ) ^ (d + 1) - (7 / 3 : ℚ) ^ (d + 1 - m) * (10 / 3 : ℚ) ^ m) +
      (3 * (2 : ℚ) ^ d - 1) * (7 / 3 : ℚ) ^ d +
      ((s : ℚ) - 1) * (7 / 3 : ℚ) ^ (2 * d + 1) < (10 / 3 : ℚ) ^ (2 * d + 1) := by
  set k : ℕ := d - m
  have hk6 : 6 ≤ k := by omega
  have hd_eq : d = m + k := by omega
  have hd1m : d + 1 - m = k + 1 := by omega
  have hprod_le : ((10 / 3 : ℚ) ^ d + (7 / 3 : ℚ) * (10 / 3 : ℚ) ^ (m + 2)) *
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
      conv_rhs => rw [show 2 * d + 1 = d + m + (k + 1) by omega, pow_add, pow_add (10 / 3 : ℚ) d m]
      rw [← h1]; ring
    have hid3 : (7 / 3 : ℚ) * (10 / 3 : ℚ) ^ (m + 2) * (10 / 3 : ℚ) ^ (d + 1) =
        (10 / 3 : ℚ) ^ (2 * d + 1) * ((7 / 3 : ℚ) * (3 / 10 : ℚ) ^ (k - 2)) := by
      have h1 : (10 / 3 : ℚ) ^ (k - 2) * (3 / 10 : ℚ) ^ (k - 2) = 1 := by
        rw [← mul_pow]; norm_num
      conv_rhs => rw [show 2 * d + 1 = m + 2 + (d + 1) + (k - 2) by omega,
        pow_add, pow_add (10 / 3 : ℚ) (m + 2) (d + 1)]
      calc (7 / 3 : ℚ) * (10 / 3 : ℚ) ^ (m + 2) * (10 / 3 : ℚ) ^ (d + 1)
          = (7 / 3 : ℚ) * ((10 / 3 : ℚ) ^ (m + 2) * (10 / 3 : ℚ) ^ (d + 1)) * 1 := by ring
        _ = _ := by rw [← h1]; ring
    rw [hd1m]; linarith [hid1, hid2, hid3, hneg]
  have h10_split : (10 / 3 : ℚ) ^ (2 * d + 1) = (10 / 3 : ℚ) * ((10 / 3 : ℚ) ^ 2) ^ d := by
    rw [pow_add, pow_mul]; ring
  have hlin_lt : (3 * (2 : ℚ) ^ d - 1) * (7 / 3 : ℚ) ^ d <
      (10 / 3 : ℚ) ^ (2 * d + 1) * ((9 / 10 : ℚ) * (21 / 50 : ℚ) ^ d) := by
    have h73pos : (0 : ℚ) < (7 / 3 : ℚ) ^ d := by positivity
    have hbase : (10 / 3 : ℚ) ^ 2 * (21 / 50 : ℚ) = 2 * (7 / 3 : ℚ) := by norm_num
    have hid : (10 / 3 : ℚ) ^ (2 * d + 1) * ((9 / 10 : ℚ) * (21 / 50 : ℚ) ^ d) =
        3 * (2 : ℚ) ^ d * (7 / 3 : ℚ) ^ d := by
      rw [h10_split, show (10 / 3 : ℚ) * ((10 / 3 : ℚ) ^ 2) ^ d *
        ((9 / 10 : ℚ) * (21 / 50 : ℚ) ^ d) =
        3 * (((10 / 3 : ℚ) ^ 2 * (21 / 50 : ℚ)) ^ d) by rw [mul_pow]; ring, hbase, mul_pow]; ring
    linarith [hid, h73pos]
  have htail_lt : ((s : ℚ) - 1) * (7 / 3 : ℚ) ^ (2 * d + 1) <
      (10 / 3 : ℚ) ^ (2 * d + 1) * ((7 / 10 : ℚ) * (2 : ℚ) ^ (m + 1) * (49 / 100 : ℚ) ^ d) := by
    have hs_lt : (s : ℚ) < (2 : ℚ) ^ (m + 1) := by exact_mod_cast hs2
    have h73pos : (0 : ℚ) < (7 / 3 : ℚ) ^ (2 * d + 1) := by positivity
    have hbase : (10 / 3 : ℚ) ^ 2 * (49 / 100 : ℚ) = (7 / 3 : ℚ) ^ 2 := by norm_num
    have hid : (10 / 3 : ℚ) ^ (2 * d + 1) *
        ((7 / 10 : ℚ) * (2 : ℚ) ^ (m + 1) * (49 / 100 : ℚ) ^ d) =
        (2 : ℚ) ^ (m + 1) * (7 / 3 : ℚ) ^ (2 * d + 1) := by
      rw [h10_split, pow_add (7 / 3 : ℚ) (2 * d) 1, pow_mul (7 / 3 : ℚ) 2 d,
        show (10 / 3 : ℚ) * ((10 / 3 : ℚ) ^ 2) ^ d *
          ((7 / 10 : ℚ) * (2 : ℚ) ^ (m + 1) * (49 / 100 : ℚ) ^ d) =
          (2 : ℚ) ^ (m + 1) * ((7 / 3 : ℚ) * ((10 / 3 : ℚ) ^ 2 * (49 / 100 : ℚ)) ^ d) by
            rw [mul_pow]; ring, hbase]; ring
    nlinarith [hid, hs_lt, h73pos]
  have ht1 : (7 / 3 : ℚ) * (3 / 10 : ℚ) ^ (k - 2) < (24 / 100 : ℚ) * (7 / 10 : ℚ) ^ (k + 1) := by
    have hpow_le : (3 / 10 : ℚ) ^ (k - 6) ≤ (7 / 10 : ℚ) ^ (k - 6) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hcoeff : (7 / 3 : ℚ) * (3 / 10 : ℚ) ^ 4 < (24 / 100 : ℚ) * (7 / 10 : ℚ) ^ 7 := by norm_num
    have hpos : (0 : ℚ) < (7 / 10 : ℚ) ^ (k - 6) := by positivity
    rw [show k - 2 = 4 + (k - 6) by omega, show k + 1 = 7 + (k - 6) by omega, pow_add, pow_add]
    have hmul : (7 / 3 : ℚ) * (3 / 10 : ℚ) ^ 4 * (3 / 10 : ℚ) ^ (k - 6) ≤
        (7 / 3 : ℚ) * (3 / 10 : ℚ) ^ 4 * (7 / 10 : ℚ) ^ (k - 6) := by gcongr
    nlinarith
  have ht2 : (9 / 10 : ℚ) * (21 / 50 : ℚ) ^ d < (2 / 100 : ℚ) * (7 / 10 : ℚ) ^ (k + 1) := by
    have hsplit : (21 / 50 : ℚ) ^ k = (3 / 5 : ℚ) ^ k * (7 / 10 : ℚ) ^ k := by
      rw [← mul_pow]; norm_num
    have hm_le : (21 / 50 : ℚ) ^ m ≤ (21 / 50 : ℚ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm2
    have hk_le : (3 / 5 : ℚ) ^ k ≤ (3 / 5 : ℚ) ^ 6 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk6
    have hcoeff : (9 / 10 : ℚ) * (21 / 50 : ℚ) ^ 2 * (3 / 5 : ℚ) ^ 6 <
        (2 / 100 : ℚ) * (7 / 10 : ℚ) := by norm_num
    have hpos : (0 : ℚ) < (7 / 10 : ℚ) ^ k := by positivity
    rw [hd_eq, pow_add, hsplit, pow_succ' (7 / 10 : ℚ) k]
    have hmul : (9 / 10 : ℚ) * (21 / 50 : ℚ) ^ m * (3 / 5 : ℚ) ^ k ≤
        (9 / 10 : ℚ) * (21 / 50 : ℚ) ^ 2 * (3 / 5 : ℚ) ^ 6 := by gcongr
    nlinarith
  have ht3 : (7 / 10 : ℚ) * (2 : ℚ) ^ (m + 1) * (49 / 100 : ℚ) ^ d <
      (24 / 100 : ℚ) * (7 / 10 : ℚ) ^ (k + 1) := by
    have hm_le : (49 / 50 : ℚ) ^ m ≤ (49 / 50 : ℚ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm2
    have hk_le : (7 / 10 : ℚ) ^ k ≤ (7 / 10 : ℚ) ^ 6 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk6
    have hcoeff : 2 * (49 / 50 : ℚ) ^ 2 * (7 / 10 : ℚ) ^ 6 < (24 / 100 : ℚ) := by norm_num
    have hpos : (0 : ℚ) < (7 / 10 : ℚ) ^ (k + 1) := by positivity
    have h49k : (49 / 100 : ℚ) ^ k = (7 / 10 : ℚ) ^ k * (7 / 10 : ℚ) ^ k := by
      rw [← mul_pow]; norm_num
    have h4950m : (2 : ℚ) ^ m * (49 / 100 : ℚ) ^ m = (49 / 50 : ℚ) ^ m := by
      rw [← mul_pow]; norm_num
    rw [show (7 / 10 : ℚ) * (2 : ℚ) ^ (m + 1) * (49 / 100 : ℚ) ^ d =
        2 * (49 / 50 : ℚ) ^ m * (7 / 10 : ℚ) ^ k * (7 / 10 : ℚ) ^ (k + 1) by
      rw [pow_succ (2 : ℚ) m, hd_eq, pow_add, h49k, pow_succ (7 / 10 : ℚ) k]
      calc _ = 2 * ((2 : ℚ) ^ m * (49 / 100 : ℚ) ^ m) * (7 / 10 : ℚ) ^ k *
            ((7 / 10 : ℚ) ^ k * (7 / 10 : ℚ)) := by ring
        _ = _ := by rw [h4950m]]
    have hmul : 2 * (49 / 50 : ℚ) ^ m * (7 / 10 : ℚ) ^ k ≤
        2 * (49 / 50 : ℚ) ^ 2 * (7 / 10 : ℚ) ^ 6 := by gcongr
    nlinarith
  have hpowM : (0 : ℚ) < (10 / 3 : ℚ) ^ (2 * d + 1) := by positivity
  have hsum_norm : 1 - (7 / 10 : ℚ) ^ (k + 1) + (7 / 3 : ℚ) * (3 / 10 : ℚ) ^ (k - 2) +
      (9 / 10 : ℚ) * (21 / 50 : ℚ) ^ d +
      (7 / 10 : ℚ) * (2 : ℚ) ^ (m + 1) * (49 / 100 : ℚ) ^ d < 1 := by
    have h7pos : (0 : ℚ) < (7 / 10 : ℚ) ^ (k + 1) := by positivity
    linarith [ht1, ht2, ht3]
  have hcomb : (10 / 3 : ℚ) ^ (2 * d + 1) *
      (1 - (7 / 10 : ℚ) ^ (k + 1) + (7 / 3 : ℚ) * (3 / 10 : ℚ) ^ (k - 2) +
        (9 / 10 : ℚ) * (21 / 50 : ℚ) ^ d +
        (7 / 10 : ℚ) * (2 : ℚ) ^ (m + 1) * (49 / 100 : ℚ) ^ d) <
      (10 / 3 : ℚ) ^ (2 * d + 1) := mul_lt_of_lt_one_right hpowM hsum_norm
  linarith [hprod_le, hlin_lt, htail_lt, hcomb]

end Subpart1M23

end Papers.arxiv_2307_03531
