module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henan Wu, Wenting Zhang, "Transposed
   Poisson Structures on the planar Galilean conformal algebra", arXiv:2310.03282,
   https://arxiv.org/abs/2310.03282v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Difference Equations for Homogeneous Half-Derivations

Solution of the integer difference equations arising from the homogeneous components of
`1/2`-derivations on the planar Galilean conformal algebra over a field `K` of characteristic zero.

## Main declarations

- `Papers.arxiv_2310_03282.eq_zero_eval_of_add_mul_sub_eq`: constancy of solutions to
  `2 * (m - n) * a (m + n) = (m + γ - n) * a m + (m - n - γ) * a n`.
- `Papers.arxiv_2310_03282.eq_const_of_shift_eq`: identification of `c` with `a` for
  `2 * (m - n) * c (m + n) = (m + γ - n) * a + (m - n - γ) * c n`.
- `Papers.arxiv_2310_03282.eq_zero_of_weight_zero_eq`: dichotomy for
  `-2 * n * b (m + n) = -n * a + (-n - γ) * b n` according to whether `γ = 0`.
- `Papers.arxiv_2310_03282.eq_zero_of_odd_weight_zero_eq`: vanishing of `(x, y)` for
  `-2 * n * y (m + n) = x + (m - n - γ) * y n`.
- `Papers.arxiv_2310_03282.eq_zero_of_right_shift_eq`: vanishing of `z` for
  `2 * (m - n) * z (m + n) = (m - n - γ) * z n`.
- `Papers.arxiv_2310_03282.eq_zero_of_neg_shift_eq`: vanishing of `w` for
  `2 * (m - n) * w (m + n) = (-n - γ) * w n`.
- `Papers.arxiv_2310_03282.eq_zero_of_heisenberg_weight_eq`: vanishing of `j` for
  `-2 * n * j (m + n) = (m - n - γ) * j n`.
- `Papers.arxiv_2310_03282.eq_zero_of_coupled_shift_eq`: vanishing of `(i, k)` for
  `2 * (m - n) * k (m + n) = i m + k n * (m - n - γ)`.
- `Papers.arxiv_2310_03282.eq_zero_of_neg_coupled_shift_eq`: vanishing of `(i, l)` for
  `2 * (m - n) * l (m + n) = -i m + (m - n - γ) * l n`.
- `Papers.arxiv_2310_03282.eq_zero_of_virasoro_to_heisenberg_eq`: vanishing of `i` for
  `2 * (m - n) * i (m + n) = (m + γ) * i m + (-n - γ) * i n`.

## Source correspondence

From Section 3 of `planar.tex` (`arXiv:2310.03282v1`):
- `\label{lemm2}` and `\label{e1}`, `\label{e9}`:
  `Papers.arxiv_2310_03282.eq_zero_eval_of_add_mul_sub_eq`.
- `\label{e2}`, `\label{e3}`: `Papers.arxiv_2310_03282.eq_const_of_shift_eq`.
- `\label{e4}`: `Papers.arxiv_2310_03282.eq_zero_of_weight_zero_eq`.
- `\label{e6}`, `\label{e10}`: `Papers.arxiv_2310_03282.eq_zero_of_odd_weight_zero_eq`.
- `\label{lemm4}` and `\label{e7}`, `\label{e12}`:
  `Papers.arxiv_2310_03282.eq_zero_of_right_shift_eq`.
- `\label{lemm5}` and `\label{e8}`, `\label{e11}`:
  `Papers.arxiv_2310_03282.eq_zero_of_neg_shift_eq`.
- `\label{lemm6}` (first) and `\label{e13}`, `\label{e14}`:
  `Papers.arxiv_2310_03282.eq_zero_of_heisenberg_weight_eq`.
- `\label{lemm6}` (second) and `\label{e15}`:
  `Papers.arxiv_2310_03282.eq_zero_of_coupled_shift_eq`.
- `\label{e16}`: `Papers.arxiv_2310_03282.eq_zero_of_neg_coupled_shift_eq`.
- `\label{lemm10}` and `\label{e17}`–`\label{e20}`:
  `Papers.arxiv_2310_03282.eq_zero_of_virasoro_to_heisenberg_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_03282

variable {K : Type*} [Field K] [CharZero K]

private lemma eq_zero_of_cast_mul_eq_zero {a : ℤ} {u : K}
    (ha : a ≠ 0) (h : (a : K) * u = 0) : u = 0 :=
  (mul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr ha)

private lemma eq_zero_of_cast_sub_mul_eq_zero {a b : ℤ} {u : K}
    (hab : a ≠ b) (h : ((a : K) - (b : K)) * u = 0) : u = 0 := by
  rw [← Int.cast_sub] at h
  exact eq_zero_of_cast_mul_eq_zero (sub_ne_zero.mpr hab) h

/-- Any sequence `a : ℤ → K` satisfying the homogeneous Witt-type difference equation with
integer shift `γ` over a field `K` of characteristic zero is constant (`a m = a 0`). -/
theorem eq_zero_eval_of_add_mul_sub_eq (γ : ℤ) (a : ℤ → K)
    (ha : ∀ m n : ℤ, 2 * ((m - n : ℤ) : K) * a (m + n) =
      ((m + γ - n : ℤ) : K) * a m + ((m - n - γ : ℤ) : K) * a n) :
    ∀ m : ℤ, a m = a 0 := by
  have hne : ∀ m : ℤ, m ≠ γ → a m = a 0 := by
    intro m hm
    have h0 := ha m 0
    rw [add_zero] at h0
    simp only [Int.cast_add, Int.cast_sub, Int.cast_zero] at h0
    exact sub_eq_zero.mp (eq_zero_of_cast_sub_mul_eq_zero hm (by linear_combination h0))
  have hγeq : a γ = a 0 := by
    by_cases hγ : γ = 0
    · subst hγ
      rfl
    · have h4 : a (4 * γ) = a 0 := hne (4 * γ) (by omega)
      have h3 : a (3 * γ) = a 0 := hne (3 * γ) (by omega)
      have h1 := ha γ (3 * γ)
      have hsum : γ + 3 * γ = 4 * γ := by omega
      rw [hsum, h4, h3] at h1
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at h1
      exact sub_eq_zero.mp (eq_zero_of_cast_mul_eq_zero hγ (by linear_combination h1))
  intro m
  by_cases hm : m = γ
  · subst hm
    exact hγeq
  · exact hne m hm

/-- Any sequence `c : ℤ → K` satisfying the affine Witt-type difference equation with constant
parameter `a : K` and integer shift `γ` over a field `K` of characteristic zero equals `a`. -/
theorem eq_const_of_shift_eq (γ : ℤ) (a : K) (c : ℤ → K)
    (hc : ∀ m n : ℤ, 2 * ((m - n : ℤ) : K) * c (m + n) =
      ((m + γ - n : ℤ) : K) * a + ((m - n - γ : ℤ) : K) * c n) :
    ∀ m : ℤ, c m = a := by
  have hc0 : c 0 = a := by
    by_cases hγ : γ = 0
    · subst hγ
      have h1 := hc 0 1
      have h0 := hc 1 0
      rw [zero_add] at h1
      rw [add_zero] at h0
      simp only [Int.cast_add, Int.cast_sub, Int.cast_zero, Int.cast_one] at h1 h0
      linear_combination -2 * h1 - h0
    · have hneg := hc (-γ) 0
      rw [add_zero] at hneg
      simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_zero] at hneg
      have h2γ : (2 * γ : ℤ) ≠ 0 := by omega
      have hneg_eq : c (-γ) = c 0 := sub_eq_zero.mp (eq_zero_of_cast_mul_eq_zero h2γ
        (by simp only [Int.cast_mul, Int.cast_ofNat]; linear_combination -hneg))
      have hpair := hc γ (-γ)
      rw [add_neg_cancel, hneg_eq] at hpair
      simp only [Int.cast_add, Int.cast_sub, Int.cast_neg] at hpair
      have h3γ : (3 * γ : ℤ) ≠ 0 := by omega
      exact sub_eq_zero.mp (eq_zero_of_cast_mul_eq_zero h3γ
        (by simp only [Int.cast_mul, Int.cast_ofNat]; linear_combination hpair))
  intro m
  by_cases hm : m = 0
  · subst hm
    exact hc0
  · have hm0 := hc m 0
    rw [add_zero, hc0] at hm0
    simp only [Int.cast_add, Int.cast_sub, Int.cast_zero] at hm0
    have h2m : (2 * m : ℤ) ≠ 0 := by omega
    exact sub_eq_zero.mp (eq_zero_of_cast_mul_eq_zero h2m
      (by simp only [Int.cast_mul, Int.cast_ofNat]; linear_combination hm0))

/-- Solutions `(a, b)` to `-2 * n * b (m + n) = -n * a + (-n - γ) * b n` over a field `K` of
characteristic zero vanish identically when `γ ≠ 0`, and satisfy `b m = a` for all `m` when
`γ = 0`. -/
theorem eq_zero_of_weight_zero_eq (γ : ℤ) (a : K) (b : ℤ → K)
    (hb : ∀ m n : ℤ, -2 * (n : K) * b (m + n) =
      -(n : K) * a + ((-n - γ : ℤ) : K) * b n) :
    (γ ≠ 0 → a = 0 ∧ ∀ m : ℤ, b m = 0) ∧ (γ = 0 → ∀ m : ℤ, b m = a) := by
  have hb_const : ∀ m : ℤ, b m = b 1 := by
    intro m
    have hm1 := hb (m - 1) 1
    have h01 := hb 0 1
    rw [sub_add_cancel] at hm1
    rw [zero_add] at h01
    have h2 : ((-2 : ℤ) : K) * (b m - b 1) = 0 := by
      simp only [Int.cast_neg, Int.cast_ofNat]
      linear_combination hm1 - h01
    exact sub_eq_zero.mp (eq_zero_of_cast_mul_eq_zero (by omega) h2)
  have hγb1 : (γ : K) * b 1 = 0 := by
    have h00 := hb 0 0
    rw [zero_add, hb_const 0] at h00
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_zero] at h00
    linear_combination h00
  have ha_eq : a = b 1 := by
    have h01 := hb 0 1
    rw [zero_add] at h01
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_one] at h01
    linear_combination h01 - hγb1
  refine ⟨fun hγ ↦ ?_, fun _ m ↦ (hb_const m).trans ha_eq.symm⟩
  have hb1 : b 1 = 0 := eq_zero_of_cast_mul_eq_zero hγ hγb1
  exact ⟨ha_eq.trans hb1, fun m ↦ (hb_const m).trans hb1⟩

/-- Any pair `(x, y)` satisfying `-2 * n * y (m + n) = x + (m - n - γ) * y n` over a field `K` of
characteristic zero satisfies `x = 0` and `y m = 0` for all `m : ℤ`. -/
theorem eq_zero_of_odd_weight_zero_eq (γ : ℤ) (x : K) (y : ℤ → K)
    (hy : ∀ m n : ℤ, -2 * (n : K) * y (m + n) =
      x + ((m - n - γ : ℤ) : K) * y n) :
    x = 0 ∧ ∀ m : ℤ, y m = 0 := by
  have hx : x = 0 := by
    have h1 := hy γ 0
    simp only [Int.cast_sub, Int.cast_zero] at h1
    linear_combination -h1
  have hy0 : y 0 = 0 := by
    have h2 := hy (γ + 1) 0
    rw [hx] at h2
    simp only [Int.cast_add, Int.cast_sub, Int.cast_zero, Int.cast_one] at h2
    linear_combination -h2
  have hy_ne : ∀ n : ℤ, n ≠ γ → y n = 0 := by
    intro n hn
    have h3 := hy 0 n
    rw [zero_add, hx] at h3
    simp only [Int.cast_sub, Int.cast_zero] at h3
    exact eq_zero_of_cast_sub_mul_eq_zero hn (by linear_combination -h3)
  refine ⟨hx, fun m ↦ ?_⟩
  by_cases hm : m = γ
  · subst hm
    by_cases hm0 : m = 0
    · subst hm0
      exact hy0
    · have h4 := hy m m
      have h2m : y (m + m) = 0 := hy_ne (m + m) (by omega)
      rw [h2m, hx] at h4
      simp only [Int.cast_sub] at h4
      exact eq_zero_of_cast_mul_eq_zero hm0 (by linear_combination h4)
  · exact hy_ne m hm

/-- Any sequence `z : ℤ → K` satisfying `2 * (m - n) * z (m + n) = (m - n - γ) * z n` over a
field `K` of characteristic zero vanishes identically. -/
theorem eq_zero_of_right_shift_eq (γ : ℤ) (z : ℤ → K)
    (hz : ∀ m n : ℤ, 2 * ((m - n : ℤ) : K) * z (m + n) =
      ((m - n - γ : ℤ) : K) * z n) :
    ∀ m : ℤ, z m = 0 := by
  have hz_ne : ∀ n : ℤ, n ≠ γ → z n = 0 := by
    intro n hn
    have h1 := hz 0 n
    rw [zero_add] at h1
    simp only [Int.cast_sub, Int.cast_zero] at h1
    exact eq_zero_of_cast_sub_mul_eq_zero hn (by linear_combination -h1)
  have hzγ : z γ = 0 := by
    by_cases hγ : γ = 0
    · subst hγ
      have h2 := hz 1 0
      rw [add_zero, hz_ne 1 (by omega)] at h2
      simp only [Int.cast_sub, Int.cast_zero, Int.cast_one] at h2
      linear_combination -h2
    · have h2 := hz (-γ) γ
      rw [neg_add_cancel, hz_ne 0 (by omega)] at h2
      simp only [Int.cast_sub, Int.cast_neg] at h2
      have h3γ : (3 * γ : ℤ) ≠ 0 := by omega
      exact eq_zero_of_cast_mul_eq_zero h3γ
        (by simp only [Int.cast_mul, Int.cast_ofNat]; linear_combination h2)
  intro m
  by_cases hm : m = γ
  · subst hm
    exact hzγ
  · exact hz_ne m hm

/-- Any sequence `w : ℤ → K` satisfying `2 * (m - n) * w (m + n) = (-n - γ) * w n` over a
field `K` of characteristic zero vanishes identically. -/
theorem eq_zero_of_neg_shift_eq (γ : ℤ) (w : ℤ → K)
    (hw : ∀ m n : ℤ, 2 * ((m - n : ℤ) : K) * w (m + n) =
      ((-n - γ : ℤ) : K) * w n) :
    ∀ m : ℤ, w m = 0 := by
  have hw_ne : ∀ n : ℤ, n ≠ γ → w n = 0 := by
    intro n hn
    have h1 := hw 0 n
    rw [zero_add] at h1
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_zero] at h1
    exact eq_zero_of_cast_sub_mul_eq_zero hn (by linear_combination -h1)
  have hwγ : w γ = 0 := by
    by_cases hγ : γ = 0
    · subst hγ
      have h2 := hw (-1) 1
      rw [neg_add_cancel, hw_ne 1 (by omega)] at h2
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_zero, Int.cast_one] at h2
      have h4 : (4 : ℤ) ≠ 0 := by omega
      exact eq_zero_of_cast_mul_eq_zero h4
        (by simp only [Int.cast_ofNat]; linear_combination -h2)
    · have h2 := hw (-γ) γ
      rw [neg_add_cancel, hw_ne 0 (by omega)] at h2
      simp only [Int.cast_sub, Int.cast_neg] at h2
      have h2γ : (2 * γ : ℤ) ≠ 0 := by omega
      exact eq_zero_of_cast_mul_eq_zero h2γ
        (by simp only [Int.cast_mul, Int.cast_ofNat]; linear_combination h2)
  intro m
  by_cases hm : m = γ
  · subst hm
    exact hwγ
  · exact hw_ne m hm

/-- Any sequence `j : ℤ → K` satisfying `-2 * n * j (m + n) = (m - n - γ) * j n` over a
field `K` of characteristic zero vanishes identically. -/
theorem eq_zero_of_heisenberg_weight_eq (γ : ℤ) (j : ℤ → K)
    (hj : ∀ m n : ℤ, -2 * (n : K) * j (m + n) =
      ((m - n - γ : ℤ) : K) * j n) :
    ∀ m : ℤ, j m = 0 :=
  (eq_zero_of_odd_weight_zero_eq γ 0 j (fun m n ↦ by
    simpa only [zero_add] using hj m n)).2

/-- Any pair of sequences `(i, k)` satisfying
`2 * (m - n) * k (m + n) = i m + k n * (m - n - γ)` over a field `K` of characteristic zero
satisfies `i m = 0` and `k n = 0` for all `m, n : ℤ`. -/
theorem eq_zero_of_coupled_shift_eq (γ : ℤ) (i k : ℤ → K)
    (hk : ∀ m n : ℤ, 2 * ((m - n : ℤ) : K) * k (m + n) =
      i m + k n * ((m - n - γ : ℤ) : K)) :
    (∀ m : ℤ, i m = 0) ∧ (∀ n : ℤ, k n = 0) := by
  have h0n : ∀ n : ℤ, ((γ : K) - (n : K)) * k n = i 0 := by
    intro n
    have h := hk 0 n
    rw [zero_add] at h
    simp only [Int.cast_sub, Int.cast_zero] at h
    linear_combination h
  have hi0 : i 0 = 0 := by
    have h := h0n γ
    linear_combination -h
  have hk_ne : ∀ n : ℤ, n ≠ γ → k n = 0 := by
    intro n hn
    exact eq_zero_of_cast_sub_mul_eq_zero hn (by linear_combination -h0n n - hi0)
  have him : ∀ m : ℤ, i m = 0 := by
    intro m
    let n : ℤ := max γ (γ - m) + 1
    have hn1 : n ≠ γ := by omega
    have hn2 : m + n ≠ γ := by omega
    have h := hk m n
    rw [hk_ne n hn1, hk_ne (m + n) hn2] at h
    linear_combination -h
  refine ⟨him, eq_zero_of_right_shift_eq γ k fun m n ↦ ?_⟩
  have h := hk m n
  rw [him m] at h
  linear_combination h

/-- Any pair of sequences `(i, l)` satisfying
`2 * (m - n) * l (m + n) = -i m + (m - n - γ) * l n` over a field `K` of characteristic zero
satisfies `i m = 0` and `l n = 0` for all `m, n : ℤ`. -/
theorem eq_zero_of_neg_coupled_shift_eq (γ : ℤ) (i l : ℤ → K)
    (hl : ∀ m n : ℤ, 2 * ((m - n : ℤ) : K) * l (m + n) =
      -i m + ((m - n - γ : ℤ) : K) * l n) :
    (∀ m : ℤ, i m = 0) ∧ (∀ n : ℤ, l n = 0) := by
  have h := eq_zero_of_coupled_shift_eq γ (fun m ↦ -i m) l fun m n ↦ by
    linear_combination hl m n
  exact ⟨fun m ↦ neg_eq_zero.mp (h.1 m), h.2⟩

/-- Any sequence `i : ℤ → K` satisfying `2 * (m - n) * i (m + n) = (m + γ) * i m + (-n - γ) * i n`
over a field `K` of characteristic zero vanishes identically. -/
theorem eq_zero_of_virasoro_to_heisenberg_eq (γ : ℤ) (i : ℤ → K)
    (hi : ∀ m n : ℤ, 2 * ((m - n : ℤ) : K) * i (m + n) =
      ((m + γ : ℤ) : K) * i m + ((-n - γ : ℤ) : K) * i n) :
    ∀ m : ℤ, i m = 0 := by
  have h0n : ∀ n : ℤ, ((γ : K) - (n : K)) * i n = (γ : K) * i 0 := by
    intro n
    have h := hi 0 n
    rw [zero_add] at h
    simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_zero] at h
    linear_combination h
  have hi0 : i 0 = 0 := by
    by_cases hγ : γ = 0
    · subst hγ
      have h1 : i 1 = 0 := eq_zero_of_cast_mul_eq_zero (by omega : (1 : ℤ) ≠ 0) (by
        have h := h0n 1
        simp only [Int.cast_zero, Int.cast_one] at h
        linear_combination -h)
      have hm1 : i (-1) = 0 := eq_zero_of_cast_mul_eq_zero (by omega : (-1 : ℤ) ≠ 0) (by
        have h := h0n (-1)
        simp only [Int.cast_neg, Int.cast_zero, Int.cast_one] at h
        linear_combination -h)
      have h := hi 1 (-1)
      rw [add_neg_cancel, h1, hm1] at h
      simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_zero, Int.cast_one] at h
      exact eq_zero_of_cast_mul_eq_zero (by omega : (4 : ℤ) ≠ 0)
        (by simp only [Int.cast_ofNat]; linear_combination h)
    · have h2γ := h0n (2 * γ)
      simp only [Int.cast_mul, Int.cast_ofNat] at h2γ
      have hi2γ : i (2 * γ) = -i 0 := sub_eq_zero.mp
        (eq_zero_of_cast_mul_eq_zero hγ (by linear_combination -h2γ))
      have hm2γ := h0n (-2 * γ)
      simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat] at hm2γ
      have him2γ : 3 * i (-2 * γ) = i 0 := sub_eq_zero.mp
        (eq_zero_of_cast_mul_eq_zero hγ (by linear_combination hm2γ))
      have h := hi (2 * γ) (-2 * γ)
      have hsum : 2 * γ + -2 * γ = 0 := by omega
      rw [hsum] at h
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat] at h
      have h32 : (32 * γ : ℤ) ≠ 0 := by omega
      exact eq_zero_of_cast_mul_eq_zero h32 (by
        simp only [Int.cast_mul, Int.cast_ofNat]
        linear_combination 3 * h + 9 * (γ : K) * hi2γ + (γ : K) * him2γ)
  have hi_ne : ∀ n : ℤ, n ≠ γ → i n = 0 := by
    intro n hn
    exact eq_zero_of_cast_sub_mul_eq_zero hn (by linear_combination -h0n n - (γ : K) * hi0)
  have hiγ : i γ = 0 := by
    by_cases hγ : γ = 0
    · subst hγ
      exact hi0
    · have h := hi (-γ) γ
      rw [neg_add_cancel, hi0] at h
      simp only [Int.cast_sub, Int.cast_neg] at h
      have h2γ : (2 * γ : ℤ) ≠ 0 := by omega
      exact eq_zero_of_cast_mul_eq_zero h2γ
        (by simp only [Int.cast_mul, Int.cast_ofNat]; linear_combination h)
  intro m
  by_cases hm : m = γ
  · subst hm
    exact hiγ
  · exact hi_ne m hm

end Papers.arxiv_2310_03282
