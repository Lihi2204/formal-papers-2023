module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Zargar, "The union-closed sets
   conjecture for non-uniform distributions", arXiv:2305.19338,
   https://arxiv.org/abs/2305.19338v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2305_19338.Functionals
public import Papers.arxiv_2305_19338.TypeI
public import Papers.arxiv_2305_19338.TypeIIIKernel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type III Positivity for `F_{k,m}`

This module proves positivity of `typeIIIFHalf k m x` on `[0, 1 / 2]` and deduces positivity of
`F_{k,m}` on all Type III two-point measures `((1 - φ) / (1 - x)) δ_x + ((φ - x) / (1 - x)) δ_1`
for `k ≥ 5`, `1 ≤ m ≤ √k`, `0 < φ < 1 / 2`, and `0 ≤ x ≤ φ` under standard Lean axioms
(`arXiv:2305.19338v2`, Section 6, lines 818–820).

## Main declarations

* `Papers.arxiv_2305_19338.typeIIIFHalf_pos`: positivity of `typeIIIFHalf k m x` for `k ≥ 5`,
  `1 ≤ m ≤ √k`, and `x ∈ [0, 1 / 2]`.
* `Papers.arxiv_2305_19338.F_km_typeIII_pos`: positivity of `F_{k,m}` on Type III two-point
  measures for `k ≥ 5`, `1 ≤ m ≤ √k`, `0 < φ < 1 / 2`, and `0 ≤ x ≤ φ`.

## Source correspondence

* Section 6 (`arXiv:2305.19338v2`, lines 818–820, 879–940): positivity at `φ = 1 / 2` and
  deduction for `0 < φ < 1 / 2` via concavity in `q`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_19338

section SumAndLogHelpers

private lemma sum_range_cast (n : ℕ) :
    (∑ j ∈ Finset.range n, (j : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private lemma sum_range_sq_cast (n : ℕ) :
    (∑ j ∈ Finset.range n, (j : ℝ) ^ 2) =
      ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private lemma sum_one_sub_div {k : ℕ} (hk : 1 ≤ k) :
    (∑ r ∈ Finset.range (k - 1), (1 - (r : ℝ) / k)) = ((k : ℝ) * ((k : ℝ) + 1) / 2 - 1) / k := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [show ∀ r : ℕ, 1 - (r : ℝ) / k = 1 - (r : ℝ) * (1 / (k : ℝ)) from fun _ ↦ by ring,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul,
    sum_range_cast, Nat.cast_sub hk, Nat.cast_one]; field_simp; ring

private lemma sum_one_sub_div_sq {k : ℕ} (hk : 1 ≤ k) :
    (∑ r ∈ Finset.range (k - 1), (1 - (r : ℝ) / k) ^ 2) =
      ((k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 - 1) / k ^ 2 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [show ∀ r : ℕ, (1 - (r : ℝ) / k) ^ 2 = (1 - (r : ℝ) * (2 / (k : ℝ))) +
      (r : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2) from fun _ ↦ by field_simp; ring, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul,
    sum_range_cast, sum_range_sq_cast, Nat.cast_sub hk, Nat.cast_one]; field_simp; ring

private lemma sum_two_sub_div {k : ℕ} (hk : 1 ≤ k) :
    (∑ r ∈ Finset.range (k - 1), (2 - (r : ℝ) / k)) =
      ((k : ℝ) - 1) * (3 * (k : ℝ) + 2) / (2 * k) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [show ∀ r : ℕ, 2 - (r : ℝ) / k = 1 + (1 - (r : ℝ) / k) from fun _ ↦ by ring,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    sum_one_sub_div hk, Nat.cast_sub hk, Nat.cast_one]; field_simp; ring

private lemma sum_two_sub_div_sq {k : ℕ} (hk : 1 ≤ k) :
    (∑ r ∈ Finset.range (k - 1), (2 - (r : ℝ) / k) ^ 2) =
      (k : ℝ) * (7 / 3 + 1 / (2 * (k : ℝ)) - 11 / (6 * (k : ℝ) ^ 2) - 1 / (k : ℝ) ^ 3) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [show ∀ r : ℕ, (2 - (r : ℝ) / k) ^ 2 = 1 + 2 * (1 - (r : ℝ) / k) +
      (1 - (r : ℝ) / k) ^ 2 from fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sum_one_sub_div hk, sum_one_sub_div_sq hk,
    Nat.cast_sub hk, Nat.cast_one]; field_simp; ring

private lemma sum_div_mul_one_sub_div {k : ℕ} (hk : 1 ≤ k) :
    (1 / (k : ℝ)) * ∑ r ∈ Finset.range (k - 1), ((r : ℝ) / k) * (1 - (r : ℝ) / k) =
      1 / 6 - 7 / (6 * (k : ℝ) ^ 2) + 1 / (k : ℝ) ^ 3 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [show ∀ r : ℕ, ((r : ℝ) / k) * (1 - (r : ℝ) / k) =
    (1 - (r : ℝ) / k) - (1 - (r : ℝ) / k) ^ 2 from fun _ ↦ by ring]
  rw [Finset.sum_sub_distrib, sum_one_sub_div hk, sum_one_sub_div_sq hk]; field_simp; ring

private lemma negMulLog_ge_quad_of_pos {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) :
    t * (1 - Real.log r) - t ^ 2 / r ≤ Real.negMulLog t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hmul := mul_le_mul_of_nonneg_left (log_le_approx ht_pos hr) ht_pos.le
    rw [show t * (Real.log r + t / r - 1) = t * Real.log r + t ^ 2 / r - t by ring] at hmul
    rw [Real.negMulLog_def]; dsimp only; linarith

private lemma div_k_negMulLog_ge {k : ℕ} (hk : 0 < (k : ℝ)) {w t c : ℝ}
    (hw : 0 ≤ w) (ht : 0 ≤ t) (hc : 0 < c) :
    (w / k) * (t * (1 - Real.log c) - t ^ 2 / (c * k)) - (w / k) * t * Real.log k ≤
      (w / k) * Real.negMulLog t := by
  have h := negMulLog_ge_quad_of_pos ht (mul_pos hc hk)
  rw [Real.log_mul hc.ne' hk.ne'] at h
  linarith [mul_le_mul_of_nonneg_left h (div_nonneg hw hk.le)]

private lemma negMulLog_ge_quad {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * (1 - t) ≤ Real.negMulLog t := by
  linarith [negMulLog_ge_quad_cubic ht0 ht1, (by positivity : 0 ≤ t * (1 - t) ^ 2 / 2)]

private lemma log_div_self_le_of_le {k b : ℕ} (hb : 3 ≤ b) (hbk : b ≤ k) :
    Real.log k / k ≤ Real.log b / b := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hlog_ge : 1 ≤ Real.log b := (by linarith [Real.log_three_gt_d9] : 1 ≤ Real.log 3).trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast hb))
  have h1 := log_le_approx hk_pos hb_pos
  have h2 : Real.log k / k ≤ (Real.log b - 1) / k + 1 / b := by
    rw [div_le_iff₀ hk_pos]
    linarith [show ((Real.log b - 1) / k + 1 / b) * k = (Real.log b - 1) + k / b by field_simp]
  have h3 : (Real.log b - 1) / k ≤ (Real.log b - 1) / b :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hlog_ge) hb_pos (by exact_mod_cast hbk)
  linarith [show (Real.log b - 1) / b + 1 / b = Real.log b / b by ring]

private lemma log_le_of_le_sqrt {k m n : ℕ} (hm1 : 1 ≤ m)
    (hm2 : (m : ℝ) ≤ Real.sqrt k) (hk : k < (n + 1) ^ 2) : Real.log m ≤ Real.log n := by
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlt : (m : ℝ) ^ 2 < ((n + 1 : ℕ) : ℝ) ^ 2 :=
    ((pow_le_pow_left₀ hm_nn hm2 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg k))).trans_lt
      (by exact_mod_cast hk)
  have hle : m ≤ n := Nat.lt_succ_iff.mp (by exact_mod_cast
    (by nlinarith only [hm_nn, hlt] : (m : ℝ) < (n + 1 : ℕ)))
  exact Real.log_le_log (Nat.cast_pos.mpr hm1) (by exact_mod_cast hle)

private lemma log_d9 :
    0.6931471803 < Real.log 2 ∧ Real.log 2 < 0.6931471808 ∧ 1.0986122885 < Real.log 3 ∧
    Real.log 3 < 1.0986122888 ∧ 1.6094379123 < Real.log 5 ∧ Real.log 5 < 1.6094379126 :=
  ⟨Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9⟩

private lemma log_one_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
private lemma log_one_third : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [one_div, Real.log_inv]
private lemma log_one_fifth : Real.log (1 / 5 : ℝ) = -Real.log 5 := by rw [one_div, Real.log_inv]
private lemma log_five_div_three : Real.log (5 / 3 : ℝ) = Real.log 5 - Real.log 3 :=
  Real.log_div (by norm_num) (by norm_num)
private lemma log_three_div_two : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
  Real.log_div (by norm_num) (by norm_num)
private lemma log_one_fourth : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
  rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
private lemma log_one_sixth : Real.log (1 / 6 : ℝ) = -Real.log 2 - Real.log 3 := by
  rw [one_div, Real.log_inv, show (6 : ℝ) = 2 * 3 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]; ring
private lemma log_one_eighth : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
  rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
private lemma log_three_div_four : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
private lemma log_three_div_sixteen : Real.log (3 / 16 : ℝ) = Real.log 3 - 4 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  norm_num
private lemma log_four_div_nine : Real.log (4 / 9 : ℝ) = 2 * Real.log 2 - 2 * Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow, Real.log_pow]; norm_num
private lemma log_five_div_nine : Real.log (5 / 9 : ℝ) = Real.log 5 - 2 * Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
  norm_num
private lemma log_four_div_three : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

end SumAndLogHelpers

section BlockReduction

private noncomputable def rngP10 (c1 lc1 t4 lt4 umin umax : ℝ) : ℝ :=
  2 * (1 - lt4) - 4 / t4 + (2 * (1 - lc1) - 2 * (1 - lt4) + 4 / t4) * umin +
    (-4 / c1) * umax ^ 2
private noncomputable def rngP11 (c1 lc1 t4 lt4 umin umax : ℝ) : ℝ :=
  (1 / 2 * (1 - lc1) - 3 / 2 * (1 - lt4) + 6 / t4) +
    (-1 / 2 * (1 - lc1) - 2 / c1 + 1 / 2 * (1 - lt4) - 2 / t4) * umax +
    (-(1 - lc1) + 2 / c1 + (1 - lt4) - 4 / t4) * umin ^ 2 + (4 / c1) * umin ^ 3
private noncomputable def rngP12 (c1 t4 umin umax : ℝ) : ℝ :=
  (-1 / (4 * c1) - 7 / (3 * t4)) + (1 / (2 * c1) - 1 / (2 * t4)) * umin +
    (3 / (4 * c1) + 11 / (6 * t4)) * umin ^ 2 + (-1 / c1 + 1 / t4) * umax ^ 3 +
    (-1 / c1) * umax ^ 4
private noncomputable def rngP20 (c2 lc2 umin umax : ℝ) : ℝ :=
  (1 - lc2) * umin + (-1 / c2) * umax ^ 2
private noncomputable def rngP21 (c2 lc2 umin umax : ℝ) : ℝ :=
  (1 / 2 * (1 - lc2) + 1 / 2) + (1 / 2 * (1 - lc2) - 1 / c2 + 1 / 2) * umax +
    (-(1 - lc2) - 1 / c2 - 1) * umax ^ 2 + (2 / c2) * umin ^ 3
private noncomputable def rngP22 (c2 umin umax : ℝ) : ℝ :=
  (-1 / (4 * c2) - 1 / 3) + (-1 / (2 * c2) - 1 / 2) * umax +
    (3 / (4 * c2) - 1 / 6) * umin ^ 2 + (1 / c2 + 1) * umin ^ 3 + (-1 / c2) * umax ^ 4
private noncomputable def rngP30 (c3 lc3 umin umax : ℝ) : ℝ :=
  (1 / 2 * (1 - lc3) - 1 / (4 * c3) + 1 / 6) + (3 / 2 * (1 - lc3) - 3 / (2 * c3)) * umax +
    (-(1 - lc3) - 5 / (4 * c3) - 7 / 6) * umax ^ 2 + (3 / c3 + 1) * umin ^ 3 +
    (-1 / c3) * umax ^ 4

private noncomputable def blkCubic (r0 lr0 P10 P11 P12 P20 P21 P22 P30 p40 x : ℝ) : ℝ :=
  (-1 / r0 + P12 - 4 * P22) * x ^ 3 +
    ((1 - lr0) + P11 + 2 * P22 - 4 * P21 + 4 * P30 + p40) * x ^ 2 +
    (P10 + 2 * P21 - 4 * P20 - 4 * P30 - 2 * p40) * x + (2 * P20 + P30 + p40)

private def blkBern (r0 lr0 c1 lc1 t4 lt4 c2 lc2 c3 lc3 p40 umin umax a b : ℝ) : Prop :=
  let P10 := rngP10 c1 lc1 t4 lt4 umin umax; let P11 := rngP11 c1 lc1 t4 lt4 umin umax
  let P12 := rngP12 c1 t4 umin umax; let P20 := rngP20 c2 lc2 umin umax
  let P21 := rngP21 c2 lc2 umin umax; let P22 := rngP22 c2 umin umax
  let P30 := rngP30 c3 lc3 umin umax; let A := -1 / r0 + P12 - 4 * P22
  let B := (1 - lr0) + P11 + 2 * P22 - 4 * P21 + 4 * P30 + p40
  let C := P10 + 2 * P21 - 4 * P20 - 4 * P30 - 2 * p40; let D := 2 * P20 + P30 + p40
  (0 < A * a ^ 3 + B * a ^ 2 + C * a + D) ∧
    (0 < A * a ^ 2 * b + B * a * (a + 2 * b) / 3 + C * (2 * a + b) / 3 + D) ∧
    (0 < A * a * b ^ 2 + B * b * (2 * a + b) / 3 + C * (a + 2 * b) / 3 + D) ∧
    (0 < A * b ^ 3 + B * b ^ 2 + C * b + D)

private lemma blkCubic_eq (r0 lr0 P10 P11 P12 P20 P21 P22 P30 p40 x : ℝ) :
    blkCubic r0 lr0 P10 P11 P12 P20 P21 P22 P30 p40 x =
      x * ((1 - lr0) * x - x ^ 2 / r0) + x * (P10 + P11 * x + P12 * x ^ 2) +
        2 * (1 - 2 * x) * (P20 + P21 * x + P22 * x ^ 2) +
        (1 - 2 * x) ^ 2 * P30 + (1 - x) ^ 2 * p40 := by dsimp [blkCubic]; ring

private lemma typeIIIFHalf_ge_blocks {k m : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) {r0 c1 t4 c2 c3 p40 : ℝ}
    (hr0 : 0 < r0) (hc1 : 0 < c1) (ht4 : 0 < t4) (hc2 : 0 < c2) (hc3 : 0 < c3)
    (hp40 : p40 ≤ (1 / 2 - 7 / (2 * (k : ℝ)) + 1 / (k : ℝ) ^ 2) * Real.log k - Real.log m) :
    let u : ℝ := 1 / (k : ℝ)
    blkCubic r0 (Real.log r0) (rngP10 c1 (Real.log c1) t4 (Real.log t4) u u)
      (rngP11 c1 (Real.log c1) t4 (Real.log t4) u u) (rngP12 c1 t4 u u)
      (rngP20 c2 (Real.log c2) u u) (rngP21 c2 (Real.log c2) u u) (rngP22 c2 u u)
      (rngP30 c3 (Real.log c3) u u) p40 x ≤ typeIIIFHalf k m x := by
  intro u
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_le : ∀ r ∈ Finset.range (k - 1), (r : ℝ) / k ≤ 1 := fun r hr ↦ (div_le_one hk_pos).mpr
    (by exact_mod_cast (Nat.lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.sub_le k 1)).le)
  rw [blkCubic_eq, typeIIIFHalf_apply]
  set α : ℝ := ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k
  have hα : 0 ≤ α := div_nonneg (by nlinarith only [hk5]) hk_pos.le
  have h0 : x * ((1 - Real.log r0) * x - x ^ 2 / r0) ≤ x * Real.negMulLog x := by
    linarith [mul_le_mul_of_nonneg_left (negMulLog_ge_quad_of_pos hx0 hr0) hx0,
      show x * (x * (1 - Real.log r0) - x ^ 2 / r0) =
        x * ((1 - Real.log r0) * x - x ^ 2 / r0) by ring]
  have h1a := div_k_negMulLog_ge hk_pos hx0 (by nlinarith only [hα, hx0] : 0 ≤ 2 + α * x) hc1
  have h1b : (x / k) * (((k : ℝ) - 1) * (2 * (1 - Real.log t4) - 4 / t4) +
      ((k : ℝ) - 1) * (3 * (k : ℝ) + 2) / (2 * k) * (4 / t4 - (1 - Real.log t4)) * x -
      ((k : ℝ) * (7 / 3 + 1 / (2 * (k : ℝ)) - 11 / (6 * (k : ℝ) ^ 2) - 1 / (k : ℝ) ^ 3)) *
        (x ^ 2 / t4)) ≤
      (x / k) * ∑ r ∈ Finset.range (k - 1), Real.negMulLog (2 - (2 - (r : ℝ) / k) * x) := by
    have hsum := Finset.sum_le_sum fun (r : ℕ) hr ↦ negMulLog_ge_quad_of_pos
      (t := 2 - (2 - (r : ℝ) / k) * x) (by
        have hrk_nn : 0 ≤ (r : ℝ) / k := div_nonneg (Nat.cast_nonneg r) hk_pos.le
        have := hr_le r hr; nlinarith only [hx0, hx1, hrk_nn, this]) ht4
    simp_rw [show ∀ r : ℕ, (2 - (2 - (r : ℝ) / k) * x) * (1 - Real.log t4) -
        (2 - (2 - (r : ℝ) / k) * x) ^ 2 / t4 = (2 * (1 - Real.log t4) - 4 / t4) +
        (2 - (r : ℝ) / k) * ((4 / t4 - (1 - Real.log t4)) * x) -
        (2 - (r : ℝ) / k) ^ 2 * (x ^ 2 / t4) from fun _ ↦ by ring, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul,
      sum_two_sub_div hk1, sum_two_sub_div_sq hk1, Nat.cast_sub hk1, Nat.cast_one] at hsum
    linarith [mul_le_mul_of_nonneg_left hsum (div_nonneg hx0 hk_pos.le : 0 ≤ x / k),
      show ((k : ℝ) - 1) * (3 * (k : ℝ) + 2) / (2 * k) * ((4 / t4 - (1 - Real.log t4)) * x) =
        ((k : ℝ) - 1) * (3 * (k : ℝ) + 2) / (2 * k) * (4 / t4 - (1 - Real.log t4)) * x by ring]
  have h1_alg : (x / k) * ((2 + α * x) * (1 - Real.log c1) - (2 + α * x) ^ 2 / (c1 * k)) +
        (x / k) * (((k : ℝ) - 1) * (2 * (1 - Real.log t4) - 4 / t4) +
          ((k : ℝ) - 1) * (3 * (k : ℝ) + 2) / (2 * k) * (4 / t4 - (1 - Real.log t4)) * x -
          ((k : ℝ) * (7 / 3 + 1 / (2 * (k : ℝ)) - 11 / (6 * (k : ℝ) ^ 2) - 1 / (k : ℝ) ^ 3)) *
            (x ^ 2 / t4)) = x * (rngP10 c1 (Real.log c1) t4 (Real.log t4) u u +
        rngP11 c1 (Real.log c1) t4 (Real.log t4) u u * x + rngP12 c1 t4 u u * x ^ 2) := by
    dsimp [α, u, rngP10, rngP11, rngP12]; field_simp [hk0, hc1.ne', ht4.ne']; ring
  have h2a := div_k_negMulLog_ge hk_pos (by linarith only [hx1] : 0 ≤ 2 * (1 - 2 * x))
    (by nlinarith only [hα, hx0] : 0 ≤ 1 + (1 + α) * x) hc2
  have h2b : (2 * (1 - 2 * x) / k) * ((((k : ℝ) * ((k : ℝ) + 1) / 2 - 1) / k) * x -
        (((k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 - 1) / k ^ 2) * x ^ 2) ≤
      (2 * (1 - 2 * x) / k) *
        ∑ r ∈ Finset.range (k - 1), Real.negMulLog (1 - (1 - (r : ℝ) / k) * x) := by
    have hsum : (∑ r ∈ Finset.range (k - 1),
          ((1 - (r : ℝ) / k) * x - (1 - (r : ℝ) / k) ^ 2 * x ^ 2)) ≤
        ∑ r ∈ Finset.range (k - 1), Real.negMulLog (1 - (1 - (r : ℝ) / k) * x) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      let w : ℝ := 1 - (r : ℝ) / k
      have hw0 : 0 ≤ w := sub_nonneg.mpr (hr_le r hr)
      have hw1 : w ≤ 1 := sub_le_self 1 (div_nonneg (Nat.cast_nonneg r) hk_pos.le)
      have h := negMulLog_ge_quad (t := 1 - w * x)
        (by nlinarith only [hw0, hw1, hx0, hx1]) (by nlinarith only [hw0, hx0])
      dsimp [w] at h; linarith [h, show (1 - (1 - (r : ℝ) / k) * x) *
        (1 - (1 - (1 - (r : ℝ) / k) * x)) = (1 - (r : ℝ) / k) * x -
        (1 - (r : ℝ) / k) ^ 2 * x ^ 2 by ring]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_one_sub_div hk1,
      sum_one_sub_div_sq hk1] at hsum
    exact mul_le_mul_of_nonneg_left hsum
      (div_nonneg (by linarith only [hx1]) hk_pos.le : 0 ≤ 2 * (1 - 2 * x) / k)
  have h2_alg : (2 * (1 - 2 * x) / k) *
          ((1 + (1 + α) * x) * (1 - Real.log c2) - (1 + (1 + α) * x) ^ 2 / (c2 * k)) +
        (2 * (1 - 2 * x) / k) * ((((k : ℝ) * ((k : ℝ) + 1) / 2 - 1) / k) * x -
          (((k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 - 1) / k ^ 2) * x ^ 2) =
      2 * (1 - 2 * x) * (rngP20 c2 (Real.log c2) u u +
        rngP21 c2 (Real.log c2) u u * x + rngP22 c2 u u * x ^ 2) := by
    dsimp [α, u, rngP20, rngP21, rngP22]; field_simp [hk0, hc2.ne']; ring
  have h3a := div_k_negMulLog_ge hk_pos (sq_nonneg (1 - 2 * x)) (by linarith only [hα] : 0 ≤ 2 + α)
    hc3
  have h3b : (1 - 2 * x) ^ 2 * (1 / 6 - 7 / (6 * (k : ℝ) ^ 2) + 1 / (k : ℝ) ^ 3) ≤
      ((1 - 2 * x) ^ 2 / k) * ∑ r ∈ Finset.range (k - 1), Real.negMulLog ((r : ℝ) / k) := by
    have hmul := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun (r : ℕ) hr ↦ negMulLog_ge_quad
      (div_nonneg (Nat.cast_nonneg r) hk_pos.le) (hr_le r hr))
      (div_nonneg (sq_nonneg (1 - 2 * x)) hk_pos.le : 0 ≤ (1 - 2 * x) ^ 2 / k)
    rw [show ((1 - 2 * x) ^ 2 / k) * ∑ r ∈ Finset.range (k - 1), ((r : ℝ) / k) * (1 - (r : ℝ) / k) =
        (1 - 2 * x) ^ 2 * ((1 / (k : ℝ)) *
          ∑ r ∈ Finset.range (k - 1), ((r : ℝ) / k) * (1 - (r : ℝ) / k)) by ring,
      sum_div_mul_one_sub_div hk1] at hmul; exact hmul
  have h3_alg : ((1 - 2 * x) ^ 2 / k) * ((2 + α) * (1 - Real.log c3) - (2 + α) ^ 2 / (c3 * k)) +
        (1 - 2 * x) ^ 2 * (1 / 6 - 7 / (6 * (k : ℝ) ^ 2) + 1 / (k : ℝ) ^ 3) =
      (1 - 2 * x) ^ 2 * rngP30 c3 (Real.log c3) u u := by
    dsimp [α, u, rngP30]; field_simp [hk0, hc3.ne']; ring
  have h4_alg : -(x / k) * (2 + α * x) * Real.log k -
        (2 * (1 - 2 * x) / k) * (1 + (1 + α) * x) * Real.log k -
        ((1 - 2 * x) ^ 2 / k) * (2 + α) * Real.log k + (1 - x) ^ 2 * Real.log ((k : ℝ) / m) =
      (1 - x) ^ 2 * ((1 / 2 - 7 / (2 * (k : ℝ)) + 1 / (k : ℝ) ^ 2) * Real.log k - Real.log m) := by
    rw [Real.log_div hk0 hm0]; dsimp [α]; field_simp [hk0]; ring
  have h4 := mul_le_mul_of_nonneg_left hp40 (sq_nonneg (1 - x))
  rw [← h4_alg] at h4
  linarith [h0, h1a, h1b, h1_alg, h2a, h2b, h2_alg, h3a, h3b, h3_alg, h4]

end BlockReduction

section FixedKCases

private def blkBernFourFixed (c10 lc10 c11 lc11 c20 lc20 p40 u : ℝ) : Prop :=
  blkBern (1 / 8) (-3 * Real.log 2) c10 lc10 2 (Real.log 2)
    c20 lc20 (3 / 4) (Real.log 3 - 2 * Real.log 2) p40 u u 0 (1 / 8) ∧
  blkBern (3 / 16) (Real.log 3 - 4 * Real.log 2) c11 lc11 (5 / 3) (Real.log 5 - Real.log 3)
    (1 / 3) (-Real.log 3) (3 / 4) (Real.log 3 - 2 * Real.log 2) p40 u u (1 / 8) (1 / 4) ∧
  blkBern (1 / 3) (-Real.log 3) c11 lc11 (3 / 2) (Real.log 3 - Real.log 2)
    (1 / 3) (-Real.log 3) (3 / 4) (Real.log 3 - 2 * Real.log 2) p40 u u (1 / 4) (3 / 8) ∧
  blkBern (4 / 9) (2 * Real.log 2 - 2 * Real.log 3) c11 lc11 (4 / 3) (2 * Real.log 2 - Real.log 3)
    (1 / 3) (-Real.log 3) (3 / 4) (Real.log 3 - 2 * Real.log 2) p40 u u (3 / 8) (1 / 2)

private lemma typeIIIFHalf_fixed_interval {k m : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) {x a b : ℝ}
    (hab : a ≤ b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1 / 2) (hx : x ∈ Set.Icc a b)
    {r0 c1 t4 c2 c3 p40 : ℝ} (hr0 : 0 < r0) (hc1 : 0 < c1) (ht4 : 0 < t4) (hc2 : 0 < c2)
    (hc3 : 0 < c3)
    (hp40 : p40 ≤ (1 / 2 - 7 / (2 * (k : ℝ)) + 1 / (k : ℝ) ^ 2) * Real.log k - Real.log m)
    (hcond : blkBern r0 (Real.log r0) c1 (Real.log c1) t4 (Real.log t4)
      c2 (Real.log c2) c3 (Real.log c3) p40 (1 / (k : ℝ)) (1 / (k : ℝ)) a b) :
    0 < typeIIIFHalf k m x :=
  (bernstein_cubic_pos hab hx hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).trans_le
    (typeIIIFHalf_ge_blocks hk hm (ha0.trans hx.1) (hx.2.trans hb1) hr0 hc1 ht4 hc2 hc3 hp40)

private lemma typeIIIFHalf_fixed_four {k m : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) {c10 lc10 c11 lc11 c20 lc20 p40 : ℝ}
    (hc10 : 0 < c10) (hlc10 : Real.log c10 = lc10) (hc11 : 0 < c11) (hlc11 : Real.log c11 = lc11)
    (hc20 : 0 < c20) (hlc20 : Real.log c20 = lc20)
    (hp40 : p40 ≤ (1 / 2 - 7 / (2 * (k : ℝ)) + 1 / (k : ℝ) ^ 2) * Real.log k - Real.log m)
    (hbern : blkBernFourFixed c10 lc10 c11 lc11 c20 lc20 p40 (1 / (k : ℝ))) :
    0 < typeIIIFHalf k m x := by
  rcases hbern with ⟨h0, h1, h2, h3⟩
  by_cases hx18 : x ≤ 1 / 8
  · rw [← log_one_eighth, ← hlc10, ← hlc20, ← log_three_div_four] at h0
    exact typeIIIFHalf_fixed_interval hk hm (by norm_num) (by norm_num) (by norm_num) ⟨hx0, hx18⟩
      (by norm_num) hc10 (by norm_num) hc20 (by norm_num) hp40 h0
  · by_cases hx14 : x ≤ 1 / 4
    · rw [← log_three_div_sixteen, ← hlc11, ← log_five_div_three, ← log_one_third,
        ← log_three_div_four] at h1
      exact typeIIIFHalf_fixed_interval hk hm (by norm_num) (by norm_num) (by norm_num)
        ⟨(not_le.mp hx18).le, hx14⟩ (by norm_num) hc11 (by norm_num) (by norm_num) (by norm_num)
        hp40 h1
    · by_cases hx38 : x ≤ 3 / 8
      · rw [← log_one_third, ← hlc11, ← log_three_div_two, ← log_three_div_four] at h2
        exact typeIIIFHalf_fixed_interval hk hm (by norm_num) (by norm_num) (by norm_num)
          ⟨(not_le.mp hx14).le, hx38⟩ (by norm_num) hc11 (by norm_num) (by norm_num) (by norm_num)
          hp40 h2
      · rw [← log_four_div_nine, ← hlc11, ← log_four_div_three, ← log_one_third,
          ← log_three_div_four] at h3
        exact typeIIIFHalf_fixed_interval hk hm (by norm_num) (by norm_num) (by norm_num)
          ⟨(not_le.mp hx38).le, hx1⟩ (by norm_num) hc11 (by norm_num) (by norm_num) (by norm_num)
          hp40 h3

private lemma typeIIIFHalf_fixed_std {k m : ℕ} (hk : 5 ≤ k) (hm1 : 1 ≤ m) {x p40 : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hp40 : p40 ≤ (1 / 2 - 7 / (2 * (k : ℝ)) + 1 / (k : ℝ) ^ 2) * Real.log k - Real.log m)
    (hbern : blkBernFourFixed (1 / 2) (-Real.log 2) (1 / 2) (-Real.log 2)
      (1 / 3) (-Real.log 3) p40 (1 / (k : ℝ))) :
    0 < typeIIIFHalf k m x :=
  typeIIIFHalf_fixed_four hk hm1 hx0 hx1 (by norm_num) log_one_half (by norm_num) log_one_half
    (by norm_num) log_one_third hp40 hbern

private lemma typeIIIFHalf_pos_5 {m : ℕ} (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt 5)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : 0 < typeIIIFHalf 5 m x := by
  have hml := log_le_of_le_sqrt hm1 hm2 (by decide : 5 < (2 + 1) ^ 2)
  refine typeIIIFHalf_fixed_four (by decide) hm1 hx0 hx1 (c10 := 1 / 2) (lc10 := -Real.log 2)
    (c11 := 3 / 4) (lc11 := Real.log 3 - 2 * Real.log 2) (c20 := 1 / 4) (lc20 := -2 * Real.log 2)
    (p40 := (-4 / 25 : ℝ) * Real.log 5 - Real.log 2) (by norm_num) log_one_half (by norm_num)
    log_three_div_four (by norm_num) log_one_fourth (by push_cast at hml ⊢; linarith) ?_
  dsimp only [blkBernFourFixed, blkBern, rngP10, rngP11, rngP12, rngP20, rngP21, rngP22, rngP30]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (ring_nf; linarith [log_d9])

private lemma typeIIIFHalf_pos_6 {m : ℕ} (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt 6)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : 0 < typeIIIFHalf 6 m x := by
  have hml := log_le_of_le_sqrt hm1 hm2 (by decide : 6 < (2 + 1) ^ 2)
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  refine typeIIIFHalf_fixed_four (by decide) hm1 hx0 hx1
    (c10 := 3 / 4) (lc10 := Real.log 3 - 2 * Real.log 2)
    (c11 := 3 / 4) (lc11 := Real.log 3 - 2 * Real.log 2) (c20 := 1 / 3) (lc20 := -Real.log 3)
    (p40 := (-1 / 18 : ℝ) * (Real.log 2 + Real.log 3) - Real.log 2) (by norm_num)
    log_three_div_four (by norm_num) log_three_div_four (by norm_num) log_one_third
    (by push_cast at hml ⊢; rw [← h6]; linarith) ?_
  dsimp only [blkBernFourFixed, blkBern, rngP10, rngP11, rngP12, rngP20, rngP21, rngP22, rngP30]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (ring_nf; linarith [log_d9])

private lemma typeIIIFHalf_pos_7 {m : ℕ} (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt 7)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : 0 < typeIIIFHalf 7 m x := by
  have hml := log_le_of_le_sqrt hm1 hm2 (by decide : 7 < (2 + 1) ^ 2)
  have h7 : Real.log 2 + Real.log 3 + 1 / 7 ≤ Real.log 7 := by
    have h := log_ge_approx (u := 7) (r := 6) (by norm_num) (by norm_num)
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h; linarith
  refine typeIIIFHalf_fixed_std (by decide) hm1 hx0 hx1
    (p40 := (1 / 49 : ℝ) * (Real.log 2 + Real.log 3 + 1 / 7) - Real.log 2)
    (by push_cast at hml ⊢; linarith) ?_
  dsimp only [blkBernFourFixed, blkBern, rngP10, rngP11, rngP12, rngP20, rngP21, rngP22, rngP30]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (ring_nf; linarith [log_d9])

private lemma typeIIIFHalf_pos_8 {m : ℕ} (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt 8)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : 0 < typeIIIFHalf 8 m x := by
  have hml := log_le_of_le_sqrt hm1 hm2 (by decide : 8 < (2 + 1) ^ 2)
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  refine typeIIIFHalf_fixed_std (by decide) hm1 hx0 hx1
    (p40 := (5 / 64 : ℝ) * (3 * Real.log 2) - Real.log 2)
    (by push_cast at hml ⊢; rw [← h8]; linarith) ?_
  dsimp only [blkBernFourFixed, blkBern, rngP10, rngP11, rngP12, rngP20, rngP21, rngP22, rngP30]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (ring_nf; linarith [log_d9])

private lemma typeIIIFHalf_pos_9 {m : ℕ} (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt 9)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : 0 < typeIIIFHalf 9 m x := by
  have hml := log_le_of_le_sqrt hm1 hm2 (by decide : 9 < (3 + 1) ^ 2)
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  refine typeIIIFHalf_fixed_four (by decide) hm1 hx0 hx1 (c10 := 1 / 2) (lc10 := -Real.log 2)
    (c11 := 1 / 2) (lc11 := -Real.log 2) (c20 := 1 / 6) (lc20 := -Real.log 2 - Real.log 3)
    (p40 := (10 / 81 : ℝ) * (2 * Real.log 3) - Real.log 3) (by norm_num) log_one_half
    (by norm_num) log_one_half (by norm_num) log_one_sixth
    (by push_cast at hml ⊢; rw [← h9]; linarith) ?_
  dsimp only [blkBernFourFixed, blkBern, rngP10, rngP11, rngP12, rngP20, rngP21, rngP22, rngP30]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (ring_nf; linarith [log_d9])

private lemma typeIIIFHalf_pos_10 {m : ℕ} (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt 10)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : 0 < typeIIIFHalf 10 m x := by
  have hml := log_le_of_le_sqrt hm1 hm2 (by decide : 10 < (3 + 1) ^ 2)
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  refine typeIIIFHalf_fixed_std (by decide) hm1 hx0 hx1
    (p40 := (4 / 25 : ℝ) * (Real.log 2 + Real.log 5) - Real.log 3)
    (by push_cast at hml ⊢; rw [← h10]; linarith) ?_
  dsimp only [blkBernFourFixed, blkBern, rngP10, rngP11, rngP12, rngP20, rngP21, rngP22, rngP30]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (ring_nf; linarith [log_d9])

private lemma typeIIIFHalf_pos_11 {m : ℕ} (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt 11)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : 0 < typeIIIFHalf 11 m x := by
  have hml := log_le_of_le_sqrt hm1 hm2 (by decide : 11 < (3 + 1) ^ 2)
  have h11 : Real.log 2 + Real.log 5 + 1 / 11 ≤ Real.log 11 := by
    have h := log_ge_approx (u := 11) (r := 10) (by norm_num) (by norm_num)
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h; linarith
  refine typeIIIFHalf_fixed_std (by decide) hm1 hx0 hx1
    (p40 := (23 / 121 : ℝ) * (Real.log 2 + Real.log 5 + 1 / 11) - Real.log 3)
    (by push_cast at hml ⊢; linarith) ?_
  dsimp only [blkBernFourFixed, blkBern, rngP10, rngP11, rngP12, rngP20, rngP21, rngP22, rngP30]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (ring_nf; linarith [log_d9])

end FixedKCases

section RangeKCases

private def rangeHalfSigns (c1 lc1 t4 lt4 c2 lc2 c3 lc3 : ℝ) : Prop :=
  (0 ≤ 2 * (1 - lc1) - 2 * (1 - lt4) + 4 / t4) ∧
  (-1 / 2 * (1 - lc1) - 2 / c1 + 1 / 2 * (1 - lt4) - 2 / t4 ≤ 0) ∧
  (0 ≤ -(1 - lc1) + 2 / c1 + (1 - lt4) - 4 / t4) ∧
  (0 ≤ 1 / (2 * c1) - 1 / (2 * t4)) ∧ (0 ≤ 3 / (4 * c1) + 11 / (6 * t4)) ∧
  (-1 / c1 + 1 / t4 ≤ 0) ∧ (0 ≤ 1 - lc2) ∧
  (1 / 2 * (1 - lc2) - 1 / c2 + 1 / 2 ≤ 0) ∧ (-(1 - lc2) - 1 / c2 - 1 ≤ 0) ∧
  (-1 / (2 * c2) - 1 / 2 ≤ 0) ∧ (0 ≤ 3 / (4 * c2) - 1 / 6) ∧
  (3 / 2 * (1 - lc3) - 3 / (2 * c3) ≤ 0) ∧ (-(1 - lc3) - 5 / (4 * c3) - 7 / 6 ≤ 0)

private def blkBernFourRange (p40 umin umax : ℝ) : Prop :=
  blkBern (1 / 8) (-3 * Real.log 2) (1 / 6) (-Real.log 2 - Real.log 3) 2 (Real.log 2)
    (1 / 8) (-3 * Real.log 2) (5 / 9) (Real.log 5 - 2 * Real.log 3) p40 umin umax 0 (1 / 8) ∧
  blkBern (3 / 16) (Real.log 3 - 4 * Real.log 2) (1 / 5) (-Real.log 5)
    (5 / 3) (Real.log 5 - Real.log 3) (1 / 6) (-Real.log 2 - Real.log 3)
    (5 / 9) (Real.log 5 - 2 * Real.log 3) p40 umin umax (1 / 8) (1 / 4) ∧
  blkBern (1 / 3) (-Real.log 3) (1 / 4) (-2 * Real.log 2) (3 / 2) (Real.log 3 - Real.log 2)
    (1 / 4) (-2 * Real.log 2) (5 / 9) (Real.log 5 - 2 * Real.log 3)
    p40 umin umax (1 / 4) (3 / 8) ∧
  blkBern (4 / 9) (2 * Real.log 2 - 2 * Real.log 3) (1 / 4) (-2 * Real.log 2)
    (4 / 3) (2 * Real.log 2 - Real.log 3) (1 / 4) (-2 * Real.log 2)
    (5 / 9) (Real.log 5 - 2 * Real.log 3) p40 umin umax (3 / 8) (1 / 2)

private lemma typeIIIFHalf_range_interval {k m : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) {x a b : ℝ}
    (hab : a ≤ b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1 / 2) (hx : x ∈ Set.Icc a b)
    {r0 c1 t4 c2 c3 p40 umin umax : ℝ} (hr0 : 0 < r0) (hc1 : 0 < c1) (ht4 : 0 < t4)
    (hc2 : 0 < c2) (hc3 : 0 < c3)
    (hp40 : p40 ≤ (1 / 2 - 7 / (2 * (k : ℝ)) + 1 / (k : ℝ) ^ 2) * Real.log k - Real.log m)
    (humin0 : 0 ≤ umin) (humin : umin ≤ 1 / (k : ℝ)) (humax : 1 / (k : ℝ) ≤ umax)
    (hsgn : rangeHalfSigns c1 (Real.log c1) t4 (Real.log t4) c2 (Real.log c2) c3 (Real.log c3))
    (hbern : blkBern r0 (Real.log r0) c1 (Real.log c1) t4 (Real.log t4) c2 (Real.log c2)
      c3 (Real.log c3) p40 umin umax a b) :
    0 < typeIIIFHalf k m x := by
  rcases hsgn with ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13⟩
  have hx0 : 0 ≤ x := ha0.trans hx.1
  have hx1 : x ≤ 1 / 2 := hx.2.trans hb1
  have hblk := typeIIIFHalf_ge_blocks hk hm hx0 hx1 hr0 hc1 ht4 hc2 hc3 hp40
  dsimp only at hblk
  let u : ℝ := 1 / (k : ℝ)
  have hu_nn : 0 ≤ u := humin0.trans humin
  have hu2_le := pow_le_pow_left₀ hu_nn humax 2
  have hu2_ge := pow_le_pow_left₀ humin0 humin 2
  have hu3_le := pow_le_pow_left₀ hu_nn humax 3
  have hu3_ge := pow_le_pow_left₀ humin0 humin 3
  have hu4_le := pow_le_pow_left₀ hu_nn humax 4
  have hP10 : rngP10 c1 (Real.log c1) t4 (Real.log t4) umin umax ≤
      rngP10 c1 (Real.log c1) t4 (Real.log t4) u u := add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left humin hs1))
    (mul_le_mul_of_nonpos_left hu2_le (div_nonpos_of_nonpos_of_nonneg (by norm_num) hc1.le))
  have hP11 : rngP11 c1 (Real.log c1) t4 (Real.log t4) umin umax ≤
      rngP11 c1 (Real.log c1) t4 (Real.log t4) u u := add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonpos_left humax hs2)) (mul_le_mul_of_nonneg_left hu2_ge hs3))
    (mul_le_mul_of_nonneg_left hu3_ge (by positivity))
  have hP12 : rngP12 c1 t4 umin umax ≤ rngP12 c1 t4 u u := add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left humin hs4))
    (mul_le_mul_of_nonneg_left hu2_ge hs5)) (mul_le_mul_of_nonpos_left hu3_le hs6))
    (mul_le_mul_of_nonpos_left hu4_le (div_nonpos_of_nonpos_of_nonneg (by norm_num) hc1.le))
  have hP20 : rngP20 c2 (Real.log c2) umin umax ≤ rngP20 c2 (Real.log c2) u u :=
    add_le_add (mul_le_mul_of_nonneg_left humin hs7)
      (mul_le_mul_of_nonpos_left hu2_le (div_nonpos_of_nonpos_of_nonneg (by norm_num) hc2.le))
  have hP21 : rngP21 c2 (Real.log c2) umin umax ≤ rngP21 c2 (Real.log c2) u u := add_le_add
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonpos_left humax hs8))
      (mul_le_mul_of_nonpos_left hu2_le hs9)) (mul_le_mul_of_nonneg_left hu3_ge (by positivity))
  have hP22 : rngP22 c2 umin umax ≤ rngP22 c2 u u := add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonpos_left humax hs10))
    (mul_le_mul_of_nonneg_left hu2_ge hs11)) (mul_le_mul_of_nonneg_left hu3_ge (by positivity)))
    (mul_le_mul_of_nonpos_left hu4_le (div_nonpos_of_nonpos_of_nonneg (by norm_num) hc2.le))
  have hP30 : rngP30 c3 (Real.log c3) umin umax ≤ rngP30 c3 (Real.log c3) u u := add_le_add
    (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonpos_left humax hs12))
      (mul_le_mul_of_nonpos_left hu2_le hs13)) (mul_le_mul_of_nonneg_left hu3_ge (by positivity)))
    (mul_le_mul_of_nonpos_left hu4_le (div_nonpos_of_nonpos_of_nonneg (by norm_num) hc3.le))
  have hB1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hP10
    (mul_le_mul_of_nonneg_right hP11 hx0)) (mul_le_mul_of_nonneg_right hP12 (sq_nonneg x))) hx0
  have hB2 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hP20
    (mul_le_mul_of_nonneg_right hP21 hx0)) (mul_le_mul_of_nonneg_right hP22 (sq_nonneg x)))
    (by linarith only [hx1] : 0 ≤ 2 * (1 - 2 * x))
  have hB3 := mul_le_mul_of_nonneg_left hP30 (sq_nonneg (1 - 2 * x))
  have hpos : 0 < blkCubic r0 (Real.log r0) (rngP10 c1 (Real.log c1) t4 (Real.log t4) umin umax)
      (rngP11 c1 (Real.log c1) t4 (Real.log t4) umin umax) (rngP12 c1 t4 umin umax)
      (rngP20 c2 (Real.log c2) umin umax) (rngP21 c2 (Real.log c2) umin umax)
      (rngP22 c2 umin umax) (rngP30 c3 (Real.log c3) umin umax) p40 x :=
    bernstein_cubic_pos hab hx hbern.1 hbern.2.1 hbern.2.2.1 hbern.2.2.2
  rw [blkCubic_eq] at hpos hblk; linarith [hpos, hB1, hB2, hB3, hblk]

private lemma typeIIIFHalf_range_four {k m : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) {umin umax p40 : ℝ}
    (humin0 : 0 ≤ umin) (humin : umin ≤ 1 / (k : ℝ)) (humax : 1 / (k : ℝ) ≤ umax)
    (hp40 : p40 ≤ (1 / 2 - 7 / (2 * (k : ℝ)) + 1 / (k : ℝ) ^ 2) * Real.log k - Real.log m)
    (hbern : blkBernFourRange p40 umin umax) : 0 < typeIIIFHalf k m x := by
  rcases hbern with ⟨h0, h1, h2, h3⟩
  by_cases hx18 : x ≤ 1 / 8
  · rw [← log_one_eighth, ← log_one_sixth, ← log_five_div_nine] at h0
    refine typeIIIFHalf_range_interval hk hm (by norm_num) (by norm_num) (by norm_num) ⟨hx0, hx18⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp40
      humin0 humin humax ?_ h0
    rw [log_one_sixth, log_one_eighth, log_five_div_nine]; dsimp only [rangeHalfSigns]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith [log_d9]
  · by_cases hx14 : x ≤ 1 / 4
    · rw [← log_three_div_sixteen, ← log_one_fifth, ← log_five_div_three, ← log_one_sixth,
        ← log_five_div_nine] at h1
      refine typeIIIFHalf_range_interval hk hm (by norm_num) (by norm_num) (by norm_num)
        ⟨(not_le.mp hx18).le, hx14⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hp40 humin0 humin humax ?_ h1
      rw [log_one_fifth, log_five_div_three, log_one_sixth, log_five_div_nine]
      dsimp only [rangeHalfSigns]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        norm_num <;> linarith [log_d9]
    · by_cases hx38 : x ≤ 3 / 8
      · rw [← log_one_third, ← log_one_fourth, ← log_three_div_two, ← log_five_div_nine] at h2
        refine typeIIIFHalf_range_interval hk hm (by norm_num) (by norm_num) (by norm_num)
          ⟨(not_le.mp hx14).le, hx38⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hp40 humin0 humin humax ?_ h2
        rw [log_one_fourth, log_three_div_two, log_five_div_nine]; dsimp only [rangeHalfSigns]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          norm_num <;> linarith [log_d9]
      · rw [← log_four_div_nine, ← log_one_fourth, ← log_four_div_three,
          ← log_five_div_nine] at h3
        refine typeIIIFHalf_range_interval hk hm (by norm_num) (by norm_num) (by norm_num)
          ⟨(not_le.mp hx38).le, hx1⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hp40 humin0 humin humax ?_ h3
        rw [log_one_fourth, log_four_div_three, log_five_div_nine]; dsimp only [rangeHalfSigns]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          norm_num <;> linarith [log_d9]

private lemma typeIIIFHalf_pos_sqrt_range {k m b : ℕ} (hk16 : 16 ≤ k) (hm1 : 1 ≤ m)
    (hm2 : (m : ℝ) ≤ Real.sqrt k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hb : 3 ≤ b) (hbk : b ≤ k) {umin umax K_log : ℝ}
    (humin0 : 0 ≤ umin) (humin : umin ≤ 1 / (k : ℝ)) (humax : 1 / (k : ℝ) ≤ umax)
    (hK : Real.log b / b ≤ K_log) (hbern : blkBernFourRange ((-7 / 2 + umin) * K_log) umin umax) :
    0 < typeIIIFHalf k m x := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hlog_m : Real.log m ≤ (1 / 2 : ℝ) * Real.log k := by
    have hsq : 2 * Real.log m ≤ Real.log k := by
      rw [show 2 * Real.log m = Real.log ((m : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (pow_pos hm_pos 2)
        ((pow_le_pow_left₀ hm_pos.le hm2 2).trans_eq (Real.sq_sqrt hk_pos.le))
    linarith
  have hlog_k_nn : 0 ≤ Real.log k / k :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))) hk_pos.le
  have hu_le : 1 / (k : ℝ) ≤ 1 / 16 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk16)
  have h1' : (-7 / 2 + umin) * K_log ≤ (-7 / 2 + umin) * (Real.log k / k) :=
    mul_le_mul_of_nonpos_left ((log_div_self_le_of_le hb hbk).trans hK) (by linarith)
  have h2' : (-7 / 2 + umin) * (Real.log k / k) ≤ (-7 / 2 + 1 / (k : ℝ)) * (Real.log k / k) :=
    mul_le_mul_of_nonneg_right (by linarith) hlog_k_nn
  have heq : (-7 / 2 + 1 / (k : ℝ)) * (Real.log k / k) =
      (-7 / (2 * (k : ℝ)) + 1 / (k : ℝ) ^ 2) * Real.log k := by field_simp [hk_pos.ne']
  have hsplit : (1 / 2 - 7 / (2 * (k : ℝ)) + 1 / (k : ℝ) ^ 2) * Real.log k =
      (1 / 2 : ℝ) * Real.log k + (-7 / (2 * (k : ℝ)) + 1 / (k : ℝ) ^ 2) * Real.log k := by ring
  exact typeIIIFHalf_range_four (by omega) hm1 hx0 hx1 humin0 humin humax
    (by linarith [h1', h2', heq, hsplit, hlog_m]) hbern

private lemma typeIIIFHalf_pos_12_15 {k m : ℕ} (hk12 : 12 ≤ k) (hk15 : k ≤ 15)
    (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 < typeIIIFHalf k m x := by
  have hml := log_le_of_le_sqrt hm1 hm2 (lt_of_le_of_lt hk15 (by decide : 15 < (3 + 1) ^ 2))
  have hk_pos : (0 : ℝ) < k := by positivity
  have humin : (1 / 15 : ℝ) ≤ 1 / (k : ℝ) :=
    one_div_le_one_div_of_le hk_pos (by exact_mod_cast hk15)
  have humax : 1 / (k : ℝ) ≤ (1 / 12 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk12)
  have hp40 : (1 / 2 - 7 / 2 * (1 / 12 : ℝ) + (1 / 15 : ℝ) ^ 2) *
        (2 * Real.log 2 + Real.log 3) - Real.log 3 ≤
      (1 / 2 - 7 / (2 * (k : ℝ)) + 1 / (k : ℝ) ^ 2) * Real.log k - Real.log m := by
    have hu2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 15) humin 2
    have hcoeff : 1 / 2 - 7 / 2 * (1 / 12 : ℝ) + (1 / 15 : ℝ) ^ 2 ≤
        1 / 2 - 7 / (2 * (k : ℝ)) + 1 / (k : ℝ) ^ 2 := by
      linarith [hu2, show 7 / (2 * (k : ℝ)) = 7 / 2 * (1 / (k : ℝ)) by ring,
        show 1 / (k : ℝ) ^ 2 = (1 / (k : ℝ)) ^ 2 by ring]
    have h12 : 2 * Real.log 2 + Real.log 3 ≤ Real.log k := by
      rw [← show Real.log 12 = 2 * Real.log 2 + Real.log 3 by
        rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow]; norm_num]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hk12)
    push_cast at hml
    linarith [mul_le_mul hcoeff h12 (by linarith [log_d9]) (by linarith), hml]
  refine typeIIIFHalf_range_four (by omega) hm1 hx0 hx1 (by norm_num) humin humax hp40 ?_
  dsimp only [blkBernFourRange, blkBern, rngP10, rngP11, rngP12, rngP20, rngP21, rngP22, rngP30]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (ring_nf; linarith [log_d9])

private lemma typeIIIFHalf_pos_16_18 {k m : ℕ} (hk16 : 16 ≤ k) (hk18 : k ≤ 18)
    (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 < typeIIIFHalf k m x := by
  refine typeIIIFHalf_pos_sqrt_range hk16 hm1 hm2 hx0 hx1 (b := 16) (by decide) hk16
    (umin := 1 / 18) (umax := 1 / 16) (K_log := Real.log 2 / 4) (by norm_num)
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk18))
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk16))
    (by rw [show ((16 : ℕ) : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring_nf; rfl) ?_
  dsimp only [blkBernFourRange, blkBern, rngP10, rngP11, rngP12, rngP20, rngP21, rngP22, rngP30]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (ring_nf; linarith [log_d9])

private lemma typeIIIFHalf_pos_19_24 {k m : ℕ} (hk19 : 19 ≤ k) (hk24 : k ≤ 24)
    (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 < typeIIIFHalf k m x := by
  refine typeIIIFHalf_pos_sqrt_range (by omega) hm1 hm2 hx0 hx1 (b := 18) (by decide) (by omega)
    (umin := 1 / 24) (umax := 1 / 19) (K_log := (Real.log 2 + 2 * Real.log 3) / 18) (by norm_num)
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk24))
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk19))
    (by rw [show ((18 : ℕ) : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; push_cast; ring_nf; rfl) ?_
  dsimp only [blkBernFourRange, blkBern, rngP10, rngP11, rngP12, rngP20, rngP21, rngP22, rngP30]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (ring_nf; linarith [log_d9])

private lemma typeIIIFHalf_pos_25_35 {k m : ℕ} (hk25 : 25 ≤ k) (hk35 : k ≤ 35)
    (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 < typeIIIFHalf k m x := by
  refine typeIIIFHalf_pos_sqrt_range (by omega) hm1 hm2 hx0 hx1 (b := 25) (by decide) hk25
    (umin := 1 / 35) (umax := 1 / 25) (K_log := 2 * Real.log 5 / 25) (by norm_num)
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk35))
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk25))
    (by rw [show ((25 : ℕ) : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; push_cast; ring_nf; rfl) ?_
  dsimp only [blkBernFourRange, blkBern, rngP10, rngP11, rngP12, rngP20, rngP21, rngP22, rngP30]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (ring_nf; linarith [log_d9])

private lemma typeIIIFHalf_pos_ge_36 {k m : ℕ} (hk36 : 36 ≤ k)
    (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 < typeIIIFHalf k m x := by
  refine typeIIIFHalf_pos_sqrt_range (by omega) hm1 hm2 hx0 hx1 (b := 36) (by decide) hk36
    (umin := 0) (umax := 1 / 36) (K_log := (Real.log 2 + Real.log 3) / 18) le_rfl (by positivity)
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk36))
    (by rw [show ((36 : ℕ) : ℝ) = (2 * 3) ^ 2 by norm_num, Real.log_pow,
      Real.log_mul (by norm_num) (by norm_num)]; push_cast; ring_nf; rfl) ?_
  dsimp only [blkBernFourRange, blkBern, rngP10, rngP11, rngP12, rngP20, rngP21, rngP22, rngP30]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (ring_nf; linarith [log_d9])

end RangeKCases

section MainTheorem

/-- Positivity of `typeIIIFHalf k m x` for `k ≥ 5`, `1 ≤ m ≤ √k`, and `x ∈ [0, 1 / 2]`. -/
theorem typeIIIFHalf_pos {k m : ℕ} (hk : 5 ≤ k) (hm1 : 1 ≤ m)
    (hm2 : (m : ℝ) ≤ Real.sqrt k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 < typeIIIFHalf k m x := by
  if h5 : k = 5 then subst h5; exact typeIIIFHalf_pos_5 hm1 hm2 hx0 hx1
  else if h6 : k = 6 then subst h6; exact typeIIIFHalf_pos_6 hm1 hm2 hx0 hx1
  else if h7 : k = 7 then subst h7; exact typeIIIFHalf_pos_7 hm1 hm2 hx0 hx1
  else if h8 : k = 8 then subst h8; exact typeIIIFHalf_pos_8 hm1 hm2 hx0 hx1
  else if h9 : k = 9 then subst h9; exact typeIIIFHalf_pos_9 hm1 hm2 hx0 hx1
  else if h10 : k = 10 then subst h10; exact typeIIIFHalf_pos_10 hm1 hm2 hx0 hx1
  else if h11 : k = 11 then subst h11; exact typeIIIFHalf_pos_11 hm1 hm2 hx0 hx1
  else if h15 : k ≤ 15 then exact typeIIIFHalf_pos_12_15 (by omega) h15 hm1 hm2 hx0 hx1
  else if h18 : k ≤ 18 then exact typeIIIFHalf_pos_16_18 (by omega) h18 hm1 hm2 hx0 hx1
  else if h24 : k ≤ 24 then exact typeIIIFHalf_pos_19_24 (by omega) h24 hm1 hm2 hx0 hx1
  else if h35 : k ≤ 35 then exact typeIIIFHalf_pos_25_35 (by omega) h35 hm1 hm2 hx0 hx1
  else exact typeIIIFHalf_pos_ge_36 (by omega) hm1 hm2 hx0 hx1

/-- Positivity of `F_{k,m}` on Type III two-point measures
`((1 - φ) / (1 - x)) δ_x + ((φ - x) / (1 - x)) δ_1` for `k ≥ 5`, `1 ≤ m ≤ √k`,
`0 < φ < 1 / 2`, and `0 ≤ x ≤ φ` (`arXiv:2305.19338v2`, Section 6, lines 818–820). -/
theorem F_km_typeIII_pos {k m : ℕ} (hk : 5 ≤ k) (hm1 : 1 ≤ m)
    (hm2 : (m : ℝ) ≤ Real.sqrt k) {φ x : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2)
    (hx0 : 0 ≤ x) (hxφ : x ≤ φ) :
    0 < F_km k m (twoPointProb x 1 ((φ - x) / (1 - x))
      ⟨hx0, hxφ.trans (by linarith)⟩ ⟨zero_le_one, le_rfl⟩
      ⟨div_nonneg (sub_nonneg.mpr hxφ) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩) := by
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, hxφ.trans (by linarith)⟩
  have hx1 : x < 1 := by linarith
  have hxφ0 : x < 1 / 2 := hxφ.trans_lt hφ1
  have hq0 : (1 / 2 - x) / (1 - x) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hlead : typeIIILead k m x ≤ 0 := typeIIILead_nonpos_of_sqrt hk hm1 hm2 hx0 hxφ0.le
  have hscaled := typeIIIScaled_eq (k := k) (m := m) (by omega) hm1 hx_mem hq0
  have hhalf : 0 < typeIIIFHalf k m x := typeIIIFHalf_pos hk hm1 hm2 hx0 hxφ0.le
  have h4sq : 0 < 4 * (1 - x) ^ 2 := by positivity
  have hright : 0 < F_km k m (twoPointProb x 1 ((1 / 2 - x) / (1 - x))
      hx_mem ⟨zero_le_one, le_rfl⟩ hq0) := by nlinarith [hscaled, hhalf, h4sq]
  have hleft : (x = 0 ∧ 0 < φ) ∨ 0 < F_km k m (diracProb x hx_mem) := by
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · exact Or.inl ⟨rfl, hφ0⟩
    · exact Or.inr (F_km_typeI_pos hk hm1 hm2 hx_pos hxφ0)
  exact F_km_twoPointProb_typeIII_pos_of_endpoints k m hx_mem hx1 hxφ hφ1.le hxφ0 hlead _ hq0
    hright hleft

end MainTheorem

end Papers.arxiv_2305_19338
