module

public import Mathlib.Analysis.MeanInequalities

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Weights, Extended Exponents, and Discrete Tail Series Estimates

This module develops the positive floor weights, extended reciprocal exponents, finite power-sum
comparisons, and tail `p`-series bounds underlying the Fourier–Legendre truncation analysis of
Y. V. Semenova and S. G. Solodky (`arXiv:2309.05425v1`, Sections 2–5).

## Main declarations

- **Positive floor weights**:
  `underlineNat`, `underlineNat_def`, `underlineNat_zero`, `underlineNat_succ`,
  `underlineNat_eq_of_one_le`, `one_le_underlineNat`, `underlineNat_pos`, `underlineNat_ne_zero`,
  `le_underlineNat`, `underlineNat_le_add_one`, `underlineNat_mono`,
  `add_half_le_two_mul_underlineNat`, `underlineNat_le_two_mul_add_half`, `underlineNat_rpow_pos`,
  `underlineNat_rpow_nonneg`, `underlineNat_rpow_ne_zero`, `one_le_underlineNat_rpow`,
  `underlineNat_mul_le`.
- **Extended reciprocal exponents**:
  `invExponent`, `invExponent_def`, `invExponent_top`, `invExponent_one`, `invExponent_of_ne_top`,
  `invExponent_coe`, `invExponent_eq_toReal_inv`, `invExponent_nonneg`, `invExponent_pos`,
  `invExponent_le_one`, `invExponent_lt_one`, `one_sub_invExponent_nonneg`,
  `one_sub_invExponent_pos`, `one_sub_invExponent_lt_one`, `one_le_conjExponent`,
  `invExponent_add_conjExponent`, `one_sub_invExponent_eq`, `invExponent_add_conj`.
- **Discrete power sums and tail `p`-series bounds**:
  `sum_Icc_add_half`, `sum_Icc_add_half_le`, `sum_Icc_nat_rpow_le`,
  `sum_Icc_nat_rpow_le_of_one_le`, `le_sum_Icc_one_nat_rpow`, `le_sum_Icc_nat_rpow`,
  `summable_nat_rpow_neg`, `summable_underlineNat_rpow_neg`, `sum_Icc_succ_rpow_neg_le`,
  `sum_Icc_rpow_neg_le`, `tsum_tail_rpow_neg_le`, `tsum_from_rpow_neg_le`,
  `tsum_from_real_rpow_neg_le`, `tsum_gt_real_rpow_neg_le`, `sum_Icc_underlineNat_rpow_neg_le`,
  `tsum_underlineNat_rpow_neg_le`, `sum_Icc_add_half_rpow_neg_le_of_one_le`,
  `sum_Icc_add_half_rpow_neg_le`, `tsum_from_add_half_rpow_neg_le`,
  `tsum_from_real_add_half_rpow_neg_le`.

## Source correspondence

- **Section 2 (weights and `\ell_p` exponents)**: `underlineNat` and `invExponent`.
- **Sections 3–5 (discrete integral comparisons and tail series estimates)**:
  `sum_Icc_nat_rpow_le`, `le_sum_Icc_nat_rpow`, `tsum_from_real_rpow_neg_le`,
  `sum_Icc_underlineNat_rpow_neg_le`, and `tsum_from_real_add_half_rpow_neg_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace Papers.arxiv_2309_05425

/-! ### Weights and extended exponents -/

/-- Positive floor weight `\underline{k} = \max\{1, k\}` cast to `ℝ`. -/
def underlineNat (k : ℕ) : ℝ :=
  (max 1 k : ℕ)

/-- Definitional equation for `underlineNat`. -/
theorem underlineNat_def (k : ℕ) : underlineNat k = (max 1 k : ℕ) :=
  rfl

@[simp]
theorem underlineNat_zero : underlineNat 0 = 1 := by
  simp [underlineNat]

@[simp]
theorem underlineNat_succ (k : ℕ) : underlineNat (k + 1) = (k : ℝ) + 1 := by
  simp [underlineNat]

/-- For `1 ≤ k`, `underlineNat k` coincides with `(k : ℝ)`. -/
theorem underlineNat_eq_of_one_le {k : ℕ} (hk : 1 ≤ k) : underlineNat k = k := by
  simp [underlineNat, max_eq_right hk]

/-- `1 ≤ underlineNat k` for all `k : ℕ`. -/
theorem one_le_underlineNat (k : ℕ) : 1 ≤ underlineNat k := by
  rw [underlineNat_def]
  exact_mod_cast le_max_left 1 k

/-- `0 < underlineNat k` for all `k : ℕ`. -/
theorem underlineNat_pos (k : ℕ) : 0 < underlineNat k :=
  zero_lt_one.trans_le (one_le_underlineNat k)

/-- `underlineNat k ≠ 0` for all `k : ℕ`. -/
theorem underlineNat_ne_zero (k : ℕ) : underlineNat k ≠ 0 :=
  (underlineNat_pos k).ne'

/-- `(k : ℝ) ≤ underlineNat k` for all `k : ℕ`. -/
theorem le_underlineNat (k : ℕ) : (k : ℝ) ≤ underlineNat k := by
  rw [underlineNat_def]
  exact_mod_cast le_max_right 1 k

/-- `underlineNat k ≤ (k : ℝ) + 1` for all `k : ℕ`. -/
theorem underlineNat_le_add_one (k : ℕ) : underlineNat k ≤ (k : ℝ) + 1 := by
  cases k with
  | zero => norm_num
  | succ k => simp

/-- `underlineNat` is monotone. -/
theorem underlineNat_mono : Monotone underlineNat := by
  intro a b hab
  rw [underlineNat_def, underlineNat_def]
  exact_mod_cast max_le_max le_rfl hab

/-- `(k : ℝ) + 1 / 2 ≤ 2 * underlineNat k` for all `k : ℕ`. -/
theorem add_half_le_two_mul_underlineNat (k : ℕ) : (k : ℝ) + 1 / 2 ≤ 2 * underlineNat k := by
  cases k with
  | zero => norm_num
  | succ k =>
    rw [underlineNat_succ]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]

/-- `underlineNat k ≤ 2 * ((k : ℝ) + 1 / 2)` for all `k : ℕ`. -/
theorem underlineNat_le_two_mul_add_half (k : ℕ) : underlineNat k ≤ 2 * ((k : ℝ) + 1 / 2) := by
  cases k with
  | zero => norm_num
  | succ k =>
    rw [underlineNat_succ]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]

/-- `0 < underlineNat k ^ α` for every `k : ℕ` and `α : ℝ`. -/
theorem underlineNat_rpow_pos (k : ℕ) (α : ℝ) : 0 < underlineNat k ^ α :=
  Real.rpow_pos_of_pos (underlineNat_pos k) α

/-- `0 ≤ underlineNat k ^ α` for every `k : ℕ` and `α : ℝ`. -/
theorem underlineNat_rpow_nonneg (k : ℕ) (α : ℝ) : 0 ≤ underlineNat k ^ α :=
  (underlineNat_rpow_pos k α).le

/-- `underlineNat k ^ α ≠ 0` for every `k : ℕ` and `α : ℝ`. -/
theorem underlineNat_rpow_ne_zero (k : ℕ) (α : ℝ) : underlineNat k ^ α ≠ 0 :=
  (underlineNat_rpow_pos k α).ne'

/-- `1 ≤ underlineNat k ^ α` when `0 ≤ α`. -/
theorem one_le_underlineNat_rpow (k : ℕ) {α : ℝ} (hα : 0 ≤ α) : 1 ≤ underlineNat k ^ α :=
  Real.one_le_rpow (one_le_underlineNat k) hα

/-- Submultiplicativity of `underlineNat`:
`underlineNat (j * k) ≤ underlineNat j * underlineNat k`. -/
theorem underlineNat_mul_le (j k : ℕ) :
    underlineNat (j * k) ≤ underlineNat j * underlineNat k := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using one_le_underlineNat k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using one_le_underlineNat j
  rw [underlineNat_eq_of_one_le (Nat.mul_pos hj hk),
    underlineNat_eq_of_one_le hj, underlineNat_eq_of_one_le hk]
  push_cast
  rfl

/-- Reciprocal exponent `1 / p` for `p : ℝ≥0∞`, with `invExponent ⊤ = 0`. -/
def invExponent (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then 0 else p.toReal⁻¹

/-- Definitional equation for `invExponent`. -/
theorem invExponent_def (p : ℝ≥0∞) :
    invExponent p = if p = ⊤ then 0 else p.toReal⁻¹ :=
  rfl

@[simp]
theorem invExponent_top : invExponent ⊤ = 0 := by
  simp [invExponent]

@[simp]
theorem invExponent_one : invExponent 1 = 1 := by
  simp [invExponent]

/-- Evaluation of `invExponent p` for finite `p ≠ ⊤`. -/
theorem invExponent_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) : invExponent p = p.toReal⁻¹ := by
  simp [invExponent, hp]

/-- Evaluation of `invExponent` on `ENNReal.ofReal p` for `0 < p`. -/
theorem invExponent_coe {p : ℝ} (hp : 0 < p) :
    invExponent (ENNReal.ofReal p) = p⁻¹ := by
  rw [invExponent_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]

/-- Equivalence between `invExponent p` and `(p⁻¹).toReal`. -/
theorem invExponent_eq_toReal_inv (p : ℝ≥0∞) : invExponent p = (p⁻¹).toReal := by
  by_cases hp : p = ⊤
  · subst hp; simp
  · rw [invExponent_of_ne_top hp, ENNReal.toReal_inv]

/-- `0 ≤ invExponent p` for all `p : ℝ≥0∞`. -/
theorem invExponent_nonneg (p : ℝ≥0∞) : 0 ≤ invExponent p := by
  rw [invExponent_eq_toReal_inv]
  exact ENNReal.toReal_nonneg

/-- `0 < invExponent p` when `0 < p` and `p ≠ ⊤`. -/
theorem invExponent_pos {p : ℝ≥0∞} (hp0 : 0 < p) (hp : p ≠ ⊤) : 0 < invExponent p := by
  rw [invExponent_of_ne_top hp]
  exact inv_pos.mpr (ENNReal.toReal_pos hp0.ne' hp)

/-- `invExponent p ≤ 1` whenever `1 ≤ p`. -/
theorem invExponent_le_one {p : ℝ≥0∞} (hp : 1 ≤ p) : invExponent p ≤ 1 := by
  by_cases htop : p = ⊤
  · subst htop; simp
  · rw [invExponent_of_ne_top htop]
    have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
    exact inv_le_one_of_one_le₀ hp1

/-- `invExponent p < 1` whenever `1 < p`. -/
theorem invExponent_lt_one {p : ℝ≥0∞} (hp : 1 < p) : invExponent p < 1 := by
  by_cases htop : p = ⊤
  · subst htop; simp
  · rw [invExponent_of_ne_top htop]
    have hp1 : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).2 hp
    exact inv_lt_one_of_one_lt₀ hp1

/-- `0 ≤ 1 - invExponent p` whenever `1 ≤ p`. -/
theorem one_sub_invExponent_nonneg {p : ℝ≥0∞} (hp : 1 ≤ p) : 0 ≤ 1 - invExponent p :=
  sub_nonneg.mpr (invExponent_le_one hp)

/-- `0 < 1 - invExponent p` whenever `1 < p`. -/
theorem one_sub_invExponent_pos {p : ℝ≥0∞} (hp : 1 < p) : 0 < 1 - invExponent p :=
  sub_pos.mpr (invExponent_lt_one hp)

/-- `1 - invExponent p < 1` whenever `0 < p` and `p ≠ ⊤`. -/
theorem one_sub_invExponent_lt_one {p : ℝ≥0∞} (hp0 : 0 < p) (hp : p ≠ ⊤) :
    1 - invExponent p < 1 :=
  sub_lt_self 1 (invExponent_pos hp0 hp)

/-- For `1 ≤ p`, its Hölder conjugate `ENNReal.conjExponent p` also satisfies `1 ≤ q`. -/
theorem one_le_conjExponent {p : ℝ≥0∞} (hp : 1 ≤ p) : 1 ≤ ENNReal.conjExponent p :=
  @ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p
    (ENNReal.HolderConjugate.conjExponent hp).symm

/-- For `1 ≤ p`, `invExponent p + invExponent (ENNReal.conjExponent p) = 1`. -/
theorem invExponent_add_conjExponent {p : ℝ≥0∞} (hp : 1 ≤ p) :
    invExponent p + invExponent (ENNReal.conjExponent p) = 1 := by
  have hc : p.HolderConjugate (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent hp
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : ENNReal.conjExponent p ≠ 0 := (zero_lt_one.trans_le (one_le_conjExponent hp)).ne'
  rw [invExponent_eq_toReal_inv, invExponent_eq_toReal_inv,
    ← ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
    hc.inv_add_inv_eq_one, ENNReal.toReal_one]

/-- For `1 ≤ p`, `1 - invExponent p = invExponent (ENNReal.conjExponent p)`. -/
theorem one_sub_invExponent_eq {p : ℝ≥0∞} (hp : 1 ≤ p) :
    1 - invExponent p = invExponent (ENNReal.conjExponent p) :=
  sub_eq_of_eq_add' (invExponent_add_conjExponent hp).symm

/-- For `1 ≤ p`, there exists `q ≥ 1` with `invExponent p + invExponent q = 1`. -/
theorem invExponent_add_conj {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ q : ℝ≥0∞, 1 ≤ q ∧ invExponent p + invExponent q = 1 :=
  ⟨ENNReal.conjExponent p, one_le_conjExponent hp, invExponent_add_conjExponent hp⟩

/-! ### Discrete sum, tail `p`-series, and integral comparison bounds -/

/-- Exact identity `∑_{l=0}^M (l + 1/2) = (M + 1)^2 / 2`. -/
theorem sum_Icc_add_half (M : ℕ) :
    ∑ l ∈ Finset.Icc 0 M, ((l : ℝ) + 1 / 2) = (((M + 1 : ℕ) : ℝ) ^ 2) / 2 := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (Nat.zero_le (M + 1)), ih]
    push_cast
    ring

/-- Upper bound `∑_{l=a}^b (l + 1/2) ≤ (b + 1)^2 / 2`. -/
theorem sum_Icc_add_half_le (a b : ℕ) :
    ∑ l ∈ Finset.Icc a b, ((l : ℝ) + 1 / 2) ≤ (((b + 1 : ℕ) : ℝ) ^ 2) / 2 := by
  rw [← sum_Icc_add_half b]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (Nat.zero_le a) le_rfl)
    fun _ _ _ ↦ by positivity

/-- Upper bound `∑_{k=a}^b k^p ≤ (b + 1)^{p + 1} / (p + 1)` for `0 ≤ p`. -/
theorem sum_Icc_nat_rpow_le {p : ℝ} (hp : 0 ≤ p) (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ p ≤ ((b + 1 : ℕ) : ℝ) ^ (p + 1) / (p + 1) := by
  have hp1 : 0 < p + 1 := by linarith
  by_cases hab : a ≤ b
  · rw [← Finset.Ico_succ_right_eq_Icc]
    have hmono : MonotoneOn (fun x : ℝ ↦ x ^ p) (Set.Icc (a : ℝ) ((b + 1 : ℕ) : ℝ)) := by
      intro x hx y _ hxy
      exact Real.rpow_le_rpow ((Nat.cast_nonneg a).trans hx.1) hxy hp
    have hsum : ∑ k ∈ Finset.Ico a (b + 1), (k : ℝ) ^ p ≤
        ∫ x in (a : ℝ)..((b + 1 : ℕ) : ℝ), x ^ p :=
      hmono.sum_le_integral_Ico (Nat.le_succ_of_le hab)
    have hint : ∫ x in (a : ℝ)..((b + 1 : ℕ) : ℝ), x ^ p =
        (((b + 1 : ℕ) : ℝ) ^ (p + 1) - (a : ℝ) ^ (p + 1)) / (p + 1) :=
      integral_rpow (Or.inl (by linarith))
    have ha0 : 0 ≤ (a : ℝ) ^ (p + 1) := Real.rpow_nonneg (Nat.cast_nonneg a) _
    exact hsum.trans (hint ▸ div_le_div_of_nonneg_right (sub_le_self _ ha0) hp1.le)
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- Upper bound `∑_{k=a}^b k^p ≤ (2^{p + 1} / (p + 1)) * b^{p + 1}` when `0 ≤ p` and `1 ≤ a`. -/
theorem sum_Icc_nat_rpow_le_of_one_le {p : ℝ} (hp : 0 ≤ p) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ p ≤ (2 ^ (p + 1) / (p + 1)) * (b : ℝ) ^ (p + 1) := by
  by_cases hb : b < a
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  have hb1 : 1 ≤ b := ha.trans (not_lt.1 hb)
  have hp1 : 0 ≤ p + 1 := by linarith
  have hle : ((b + 1 : ℕ) : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast show b + 1 ≤ 2 * b by omega
  calc ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ p
      ≤ ((b + 1 : ℕ) : ℝ) ^ (p + 1) / (p + 1) := sum_Icc_nat_rpow_le hp a b
    _ ≤ (2 * (b : ℝ)) ^ (p + 1) / (p + 1) := by gcongr
    _ = (2 ^ (p + 1) / (p + 1)) * (b : ℝ) ^ (p + 1) := by
        rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg b)]; ring

/-- Lower bound `M^{p + 1} / (p + 1) ≤ ∑_{k=1}^M k^p` for `0 ≤ p`. -/
theorem le_sum_Icc_one_nat_rpow {p : ℝ} (hp : 0 ≤ p) (M : ℕ) :
    (M : ℝ) ^ (p + 1) / (p + 1) ≤ ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ p := by
  have hp1 : 0 < p + 1 := by linarith
  cases M with
  | zero => simp [Real.zero_rpow hp1.ne']
  | succ M =>
    have hmono : MonotoneOn (fun x : ℝ ↦ x ^ p)
        (Set.Icc ((0 : ℕ) : ℝ) ((M + 1 : ℕ) : ℝ)) := by
      intro x hx y _ hxy
      exact Real.rpow_le_rpow ((Nat.cast_nonneg 0).trans hx.1) hxy hp
    have hint : ∫ x in ((0 : ℕ) : ℝ)..((M + 1 : ℕ) : ℝ), x ^ p ≤
        ∑ k ∈ Finset.Ico 0 (M + 1), ((k + 1 : ℕ) : ℝ) ^ p := by
      simpa using hmono.integral_le_sum_Ico (Nat.zero_le (M + 1))
    have hint_eq : ∫ x in ((0 : ℕ) : ℝ)..((M + 1 : ℕ) : ℝ), x ^ p =
        ((M + 1 : ℕ) : ℝ) ^ (p + 1) / (p + 1) := by
      rw [integral_rpow (Or.inl (by linarith)), Nat.cast_zero, Real.zero_rpow hp1.ne', sub_zero]
    have hsum_eq : ∑ k ∈ Finset.Ico 0 (M + 1), ((k + 1 : ℕ) : ℝ) ^ p =
        ∑ k ∈ Finset.Icc 1 (M + 1), (k : ℝ) ^ p := by
      rw [Finset.sum_Ico_add' (fun k : ℕ ↦ (k : ℝ) ^ p) 0 (M + 1) 1,
        zero_add, ← Order.succ_eq_add_one (M + 1), Finset.Ico_succ_right_eq_Icc]
    simpa only [Nat.succ_eq_add_one] using hint_eq.symm.le.trans (hint.trans_eq hsum_eq)

/-- Lower bound `((b + 1 - a : ℕ) : ℝ)^{p + 1} / (p + 1) ≤ ∑_{k=a}^b k^p` for `0 ≤ p` and
`1 ≤ a ≤ b`. -/
theorem le_sum_Icc_nat_rpow {p : ℝ} (hp : 0 ≤ p) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((b + 1 - a : ℕ) : ℝ) ^ (p + 1) / (p + 1) ≤ ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ p := by
  let m := b + 1 - a
  have hm : ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ p ≤ ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ p := by
    let emb : ℕ ↪ ℕ := ⟨fun k ↦ k + (a - 1), fun x y h ↦ Nat.add_right_cancel h⟩
    have hinj : (Finset.Icc 1 m).map emb ⊆ Finset.Icc a b := by
      intro x hx
      rcases Finset.mem_map.1 hx with ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk ⊢
      change a ≤ k + (a - 1) ∧ k + (a - 1) ≤ b
      dsimp only [m] at hk
      omega
    calc ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ p
        ≤ ∑ k ∈ Finset.Icc 1 m, ((k + (a - 1) : ℕ) : ℝ) ^ p :=
          Finset.sum_le_sum fun k _ ↦ Real.rpow_le_rpow (Nat.cast_nonneg k)
            (by exact_mod_cast Nat.le_add_right k (a - 1)) hp
      _ = ∑ k ∈ (Finset.Icc 1 m).map emb, (k : ℝ) ^ p := by rw [Finset.sum_map]; rfl
      _ ≤ ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg hinj
            fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p
  exact (le_sum_Icc_one_nat_rpow hp m).trans hm

/-- Summability of `(k : ℝ) ^ (-α)` for `1 < α`. -/
theorem summable_nat_rpow_neg {α : ℝ} (hα : 1 < α) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ (-α)) :=
  Real.summable_nat_rpow.mpr (by linarith)

/-- Summability of `underlineNat k ^ (-α)` for `1 < α`. -/
theorem summable_underlineNat_rpow_neg {α : ℝ} (hα : 1 < α) :
    Summable (fun k : ℕ ↦ underlineNat k ^ (-α)) := by
  refine (summable_nat_rpow_neg hα).congr_atTop ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  rw [underlineNat_eq_of_one_le hk]

/-- Finite tail bound `∑_{k = N + 1}^M k^{-α} ≤ (α - 1)⁻¹ * N^{1 - α}` for `1 < α` and `1 ≤ N`. -/
theorem sum_Icc_succ_rpow_neg_le {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) :
    ∑ k ∈ Finset.Icc (N + 1) M, (k : ℝ) ^ (-α) ≤ (α - 1)⁻¹ * (N : ℝ) ^ (1 - α) := by
  have hαpos : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  by_cases hNM : N + 1 ≤ M
  · have hNM' : N ≤ M := Nat.le_of_succ_le hNM
    have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-α)) (Set.Icc (N : ℝ) (M : ℝ)) := by
      intro x hx y _ hxy
      exact Real.rpow_le_rpow_of_nonpos (hNpos.trans_le hx.1) hxy (neg_nonpos.mpr hαpos.le)
    have hsum : ∑ k ∈ Finset.Ico N M, ((k + 1 : ℕ) : ℝ) ^ (-α) ≤
        ∫ x in (N : ℝ)..(M : ℝ), x ^ (-α) :=
      hanti.sum_le_integral_Ico hNM'
    have hsum_eq : ∑ k ∈ Finset.Ico N M, ((k + 1 : ℕ) : ℝ) ^ (-α) =
        ∑ k ∈ Finset.Icc (N + 1) M, (k : ℝ) ^ (-α) := by
      rw [Finset.sum_Ico_add' (fun k : ℕ ↦ (k : ℝ) ^ (-α)) N M 1,
        ← Order.succ_eq_add_one M, Finset.Ico_succ_right_eq_Icc]
    have h0notin : (0 : ℝ) ∉ Set.uIcc (N : ℝ) (M : ℝ) := by
      rw [Set.uIcc_of_le (by exact_mod_cast hNM')]
      intro hmem; linarith [hmem.1]
    have hint : ∫ x in (N : ℝ)..(M : ℝ), x ^ (-α) =
        ((M : ℝ) ^ (1 - α) - (N : ℝ) ^ (1 - α)) / (1 - α) := by
      rw [integral_rpow (Or.inr ⟨by linarith, h0notin⟩)]; ring_nf
    have hbound : ((M : ℝ) ^ (1 - α) - (N : ℝ) ^ (1 - α)) / (1 - α) ≤
        (α - 1)⁻¹ * (N : ℝ) ^ (1 - α) := by
      have hM0 : 0 ≤ (M : ℝ) ^ (1 - α) := Real.rpow_nonneg (Nat.cast_nonneg M) _
      have hrewrite : ((M : ℝ) ^ (1 - α) - (N : ℝ) ^ (1 - α)) / (1 - α) =
          ((N : ℝ) ^ (1 - α) - (M : ℝ) ^ (1 - α)) / (α - 1) := by
        have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.ne
        have h2 : α - 1 ≠ 0 := hα1.ne'
        field_simp; ring
      rw [hrewrite]
      calc ((N : ℝ) ^ (1 - α) - (M : ℝ) ^ (1 - α)) / (α - 1)
          ≤ (N : ℝ) ^ (1 - α) / (α - 1) :=
            div_le_div_of_nonneg_right (sub_le_self _ hM0) hα1.le
        _ = (α - 1)⁻¹ * (N : ℝ) ^ (1 - α) := by rw [div_eq_inv_mul]
    rw [← hsum_eq]
    exact hsum.trans (hint ▸ hbound)
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- Finite sum bound `∑_{k = N}^M k^{-α} ≤ (α / (α - 1)) * N^{1 - α}` for `1 < α` and `1 ≤ N`. -/
theorem sum_Icc_rpow_neg_le {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) :
    ∑ k ∈ Finset.Icc N M, (k : ℝ) ^ (-α) ≤ (α / (α - 1)) * (N : ℝ) ^ (1 - α) := by
  by_cases hNM : N ≤ M
  · have hsplit : ∑ k ∈ Finset.Icc N M, (k : ℝ) ^ (-α) =
        (N : ℝ) ^ (-α) + ∑ k ∈ Finset.Icc (N + 1) M, (k : ℝ) ^ (-α) := by
      rw [← Finset.insert_Icc_succ_left_eq_Icc hNM,
        Finset.sum_insert (by simp), Order.succ_eq_add_one]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hfirst : (N : ℝ) ^ (-α) ≤ (N : ℝ) ^ (1 - α) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have htail := sum_Icc_succ_rpow_neg_le hα hN M
    have hcoeff : 1 + (α - 1)⁻¹ = α / (α - 1) := by
      have : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne'
      field_simp; ring
    calc ∑ k ∈ Finset.Icc N M, (k : ℝ) ^ (-α)
        ≤ (N : ℝ) ^ (1 - α) + (α - 1)⁻¹ * (N : ℝ) ^ (1 - α) := by linarith
      _ = (1 + (α - 1)⁻¹) * (N : ℝ) ^ (1 - α) := by ring
      _ = (α / (α - 1)) * (N : ℝ) ^ (1 - α) := by rw [hcoeff]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have hα1 : 0 < α - 1 := sub_pos.mpr hα
    positivity

/-- Helper lifting a uniform `Icc` bound to a conditional `tsum` bound. -/
private theorem tsum_if_le_of_sum_Icc_le {f : ℕ → ℝ} (hf_nonneg : ∀ k, 0 ≤ f k)
    {a : ℕ} {B : ℝ} (hIcc : ∀ M : ℕ, ∑ k ∈ Finset.Icc a M, f k ≤ B) :
    ∑' k : ℕ, (if a ≤ k then f k else 0) ≤ B := by
  refine Real.tsum_le_of_sum_le (fun k ↦ by split_ifs <;> [exact hf_nonneg k; exact le_rfl])
    fun s ↦ ?_
  let M := s.sup id
  have hsub : s.filter (fun k ↦ a ≤ k) ⊆ Finset.Icc a M := by
    intro k hk
    rw [Finset.mem_filter] at hk
    exact Finset.mem_Icc.2 ⟨hk.2, Finset.le_sup (f := id) hk.1⟩
  calc ∑ k ∈ s, (if a ≤ k then f k else 0)
      = ∑ k ∈ s.filter (fun k ↦ a ≤ k), f k := by rw [Finset.sum_filter]
    _ ≤ ∑ k ∈ Finset.Icc a M, f k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hf_nonneg k
    _ ≤ B := hIcc M

/-- Infinite tail bound `∑'_{k ≥ N + 1} k^{-α} ≤ (α - 1)⁻¹ * N^{1 - α}` for `1 < α` and `1 ≤ N`. -/
theorem tsum_tail_rpow_neg_le {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 1 ≤ N) :
    ∑' k : ℕ, (if N + 1 ≤ k then (k : ℝ) ^ (-α) else 0) ≤ (α - 1)⁻¹ * (N : ℝ) ^ (1 - α) :=
  tsum_if_le_of_sum_Icc_le (fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _)
    (sum_Icc_succ_rpow_neg_le hα hN)

/-- Infinite tail bound `∑'_{k ≥ N} k^{-α} ≤ (α / (α - 1)) * N^{1 - α}` for `1 < α` and `1 ≤ N`. -/
theorem tsum_from_rpow_neg_le {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 1 ≤ N) :
    ∑' k : ℕ, (if N ≤ k then (k : ℝ) ^ (-α) else 0) ≤ (α / (α - 1)) * (N : ℝ) ^ (1 - α) :=
  tsum_if_le_of_sum_Icc_le (fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _)
    (sum_Icc_rpow_neg_le hα hN)

/-- Infinite tail bound with real cutoff `R > 0`:
`∑'_{k : ℕ} (if R ≤ k then k^{-α} else 0) ≤ (α / (α - 1)) * R^{1 - α}` for `1 < α`. -/
theorem tsum_from_real_rpow_neg_le {α R : ℝ} (hα : 1 < α) (hR : 0 < R) :
    ∑' k : ℕ, (if R ≤ (k : ℝ) then (k : ℝ) ^ (-α) else 0) ≤ (α / (α - 1)) * R ^ (1 - α) := by
  let N := ⌈R⌉₊
  have hN : 1 ≤ N := Nat.ceil_pos.mpr hR
  have hiff : ∀ k : ℕ, (R ≤ (k : ℝ)) ↔ (N ≤ k) := fun _ ↦ Nat.ceil_le.symm
  simp_rw [hiff]
  refine (tsum_from_rpow_neg_le hα hN).trans ?_
  have hα1 : 0 ≤ α / (α - 1) := div_nonneg (zero_lt_one.trans hα).le (sub_pos.mpr hα).le
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hR (Nat.le_ceil R) (by linarith)) hα1

/-- Infinite tail bound with strict real cutoff `R > 0`:
`∑'_{k : ℕ} (if R < k then k^{-α} else 0) ≤ (α / (α - 1)) * R^{1 - α}` for `1 < α`. -/
theorem tsum_gt_real_rpow_neg_le {α R : ℝ} (hα : 1 < α) (hR : 0 < R) :
    ∑' k : ℕ, (if R < (k : ℝ) then (k : ℝ) ^ (-α) else 0) ≤ (α / (α - 1)) * R ^ (1 - α) := by
  have hsum_gt : Summable (fun k : ℕ ↦ if R < (k : ℝ) then (k : ℝ) ^ (-α) else 0) :=
    (summable_nat_rpow_neg hα).of_nonneg_of_le
      (fun k ↦ by split_ifs <;> [exact Real.rpow_nonneg (Nat.cast_nonneg k) _; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (Nat.cast_nonneg k) _])
  have hsum_ge : Summable (fun k : ℕ ↦ if R ≤ (k : ℝ) then (k : ℝ) ^ (-α) else 0) :=
    (summable_nat_rpow_neg hα).of_nonneg_of_le
      (fun k ↦ by split_ifs <;> [exact Real.rpow_nonneg (Nat.cast_nonneg k) _; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (Nat.cast_nonneg k) _])
  refine le_trans (hsum_gt.tsum_le_tsum (fun k ↦ ?_) hsum_ge) (tsum_from_real_rpow_neg_le hα hR)
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 h1.le
  · exact Real.rpow_nonneg (Nat.cast_nonneg k) _
  · exact le_rfl

/-- Finite weighted `p`-series bound `∑_{j=0}^M underlineNat j ^ (-α) ≤ 1 + α / (α - 1)`
for `1 < α`. -/
theorem sum_Icc_underlineNat_rpow_neg_le {α : ℝ} (hα : 1 < α) (M : ℕ) :
    ∑ j ∈ Finset.Icc 0 M, underlineNat j ^ (-α) ≤ 1 + α / (α - 1) := by
  rw [← Finset.insert_Icc_succ_left_eq_Icc (Nat.zero_le M), Finset.sum_insert (by simp),
    underlineNat_zero, Real.one_rpow, Order.succ_eq_add_one, zero_add]
  have heq : ∑ j ∈ Finset.Icc 1 M, underlineNat j ^ (-α) =
      ∑ j ∈ Finset.Icc 1 M, (j : ℝ) ^ (-α) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [underlineNat_eq_of_one_le (Finset.mem_Icc.1 hj).1]
  rw [heq]
  have htail := sum_Icc_rpow_neg_le hα (N := 1) le_rfl M
  rw [Nat.cast_one, Real.one_rpow, mul_one] at htail
  linarith

/-- Infinite weighted `p`-series bound `∑' j, underlineNat j ^ (-α) ≤ 1 + α / (α - 1)`
for `1 < α`. -/
theorem tsum_underlineNat_rpow_neg_le {α : ℝ} (hα : 1 < α) :
    ∑' j : ℕ, underlineNat j ^ (-α) ≤ 1 + α / (α - 1) := by
  refine Real.tsum_le_of_sum_le (fun j ↦ underlineNat_rpow_nonneg j (-α)) fun s ↦ ?_
  let M := s.sup id
  have hsub : s ⊆ Finset.Icc 0 M :=
    fun j hj ↦ Finset.mem_Icc.2 ⟨Nat.zero_le j, Finset.le_sup (f := id) hj⟩
  calc ∑ j ∈ s, underlineNat j ^ (-α)
      ≤ ∑ j ∈ Finset.Icc 0 M, underlineNat j ^ (-α) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ underlineNat_rpow_nonneg _ _
    _ ≤ 1 + α / (α - 1) := sum_Icc_underlineNat_rpow_neg_le hα M

/-- Finite tail bound for shifted half-integer weights `(l + 1 / 2) ^ (-α)` when `1 ≤ N`
and `1 < α`. -/
theorem sum_Icc_add_half_rpow_neg_le_of_one_le {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 1 ≤ N)
    (M : ℕ) :
    ∑ l ∈ Finset.Icc N M, ((l : ℝ) + 1 / 2) ^ (-α) ≤ (α / (α - 1)) * (N : ℝ) ^ (1 - α) := by
  have hle : ∑ l ∈ Finset.Icc N M, ((l : ℝ) + 1 / 2) ^ (-α) ≤
      ∑ l ∈ Finset.Icc N M, (l : ℝ) ^ (-α) := by
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hN.trans (Finset.mem_Icc.1 hl).1
    exact Real.rpow_le_rpow_of_nonpos hlpos (by linarith) (by linarith)
  exact hle.trans (sum_Icc_rpow_neg_le hα hN M)

/-- Finite bound for shifted half-integer weights `∑_{l=a}^b (l + 1 / 2) ^ (-α)` for `1 < α`. -/
theorem sum_Icc_add_half_rpow_neg_le {α : ℝ} (hα : 1 < α) (a b : ℕ) :
    ∑ l ∈ Finset.Icc a b, ((l : ℝ) + 1 / 2) ^ (-α) ≤ 2 ^ α * (1 + α / (α - 1)) := by
  have hterm : ∀ l : ℕ, ((l : ℝ) + 1 / 2) ^ (-α) ≤ 2 ^ α * underlineNat l ^ (-α) := by
    intro l
    have hlow : (1 / 2 : ℝ) * underlineNat l ≤ (l : ℝ) + 1 / 2 := by
      linarith [underlineNat_le_two_mul_add_half l]
    have hlow_pos : 0 < (1 / 2 : ℝ) * underlineNat l := by positivity [underlineNat_pos l]
    calc ((l : ℝ) + 1 / 2) ^ (-α)
        ≤ ((1 / 2 : ℝ) * underlineNat l) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos hlow_pos hlow (by linarith)
      _ = (1 / 2 : ℝ) ^ (-α) * underlineNat l ^ (-α) :=
          Real.mul_rpow (by norm_num) (underlineNat_pos l).le
      _ = 2 ^ α * underlineNat l ^ (-α) := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  calc ∑ l ∈ Finset.Icc a b, ((l : ℝ) + 1 / 2) ^ (-α)
      ≤ ∑ l ∈ Finset.Icc 0 b, ((l : ℝ) + 1 / 2) ^ (-α) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (Nat.zero_le a) le_rfl)
          fun _ _ _ ↦ by positivity
    _ ≤ ∑ l ∈ Finset.Icc 0 b, 2 ^ α * underlineNat l ^ (-α) :=
        Finset.sum_le_sum fun l _ ↦ hterm l
    _ = 2 ^ α * ∑ l ∈ Finset.Icc 0 b, underlineNat l ^ (-α) := by rw [← Finset.mul_sum]
    _ ≤ 2 ^ α * (1 + α / (α - 1)) := by
        gcongr; exact sum_Icc_underlineNat_rpow_neg_le hα b

/-- Infinite tail bound `∑'_{l ≥ N} (l + 1 / 2) ^ (-α) ≤ (α / (α - 1)) * N ^ (1 - α)`
for `1 < α` and `1 ≤ N`. -/
theorem tsum_from_add_half_rpow_neg_le {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 1 ≤ N) :
    ∑' l : ℕ, (if N ≤ l then ((l : ℝ) + 1 / 2) ^ (-α) else 0) ≤
      (α / (α - 1)) * (N : ℝ) ^ (1 - α) :=
  tsum_if_le_of_sum_Icc_le (fun _ ↦ by positivity)
    (sum_Icc_add_half_rpow_neg_le_of_one_le hα hN)

/-- Infinite tail bound with real cutoff `R > 0`:
`∑'_{l : ℕ} (if R ≤ l then (l + 1 / 2) ^ (-α) else 0) ≤ (α / (α - 1)) * R ^ (1 - α)`. -/
theorem tsum_from_real_add_half_rpow_neg_le {α R : ℝ} (hα : 1 < α) (hR : 0 < R) :
    ∑' l : ℕ, (if R ≤ (l : ℝ) then ((l : ℝ) + 1 / 2) ^ (-α) else 0) ≤
      (α / (α - 1)) * R ^ (1 - α) := by
  let N := ⌈R⌉₊
  have hN : 1 ≤ N := Nat.ceil_pos.mpr hR
  have hiff : ∀ l : ℕ, (R ≤ (l : ℝ)) ↔ (N ≤ l) := fun _ ↦ Nat.ceil_le.symm
  simp_rw [hiff]
  refine (tsum_from_add_half_rpow_neg_le hα hN).trans ?_
  have hα1 : 0 ≤ α / (α - 1) := div_nonneg (zero_lt_one.trans hα).le (sub_pos.mpr hα).le
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hR (Nat.le_ceil R) (by linarith)) hα1

end Papers.arxiv_2309_05425
