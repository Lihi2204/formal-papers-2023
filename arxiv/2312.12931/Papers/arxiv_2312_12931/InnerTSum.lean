module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Moucha, "Spectral synthesis of the
   invariant Laplacian and complexified spherical harmonics", arXiv:2312.12931,
   https://arxiv.org/abs/2312.12931, DOI: https://doi.org/10.4064/sm240507-14-1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation

/-!
# Inner `t`-Sum Reduction via Sheppard–Whipple Transformations

Formalization of `\label{lem:tSum}` (`(L1)`, Section 8.3) of Annika Moucha, *Spectral synthesis of
the invariant Laplacian and complexified spherical harmonics* (`arXiv:2312.12931`):

1. Branch `(T1)` (`tSum_of_add_le`, `d + s ≤ n`) and branch `(T2)` (`tSum_of_le_add`,
   `n ≤ d + s`).
2. Andrews–Askey–Roy Corollary 3.3.5 (`terminating_3F2_one_rewriting` and
   `complex_terminating_3F2_one_rewriting`).
3. Unified pole-free `₃F₂(1)` evaluation `tSum_eq` across both `n ≤ d + s` and `n ≥ d + s`.

## Main declarations

* `Papers.arxiv_2312_12931.tSum_of_add_le`,
  `Papers.arxiv_2312_12931.tSum_of_le_add`,
  `Papers.arxiv_2312_12931.terminating_3F2_one_rewriting`,
  `Papers.arxiv_2312_12931.complex_terminating_3F2_one_rewriting`,
  `Papers.arxiv_2312_12931.tSum_eq`.

## Source correspondence

* `SchauderBasesSphericalHarmonics17Dec.tex`:
  `\label{eq:tsumhard}` (`l.1691`), `\label{eq:tsumeasy}` (`l.1697`), `\label{eq:rewritingT2}`
  (`l.1705`), and `\label{lem:tSum}` / `\label{eq:tsum}` (`l.1552–1558`).
-/

public section

namespace Papers.arxiv_2312_12931

open Finset Polynomial
open scoped Nat

private lemma factorial_cast_ne_zero {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero

private lemma neg_one_pow_cube {R : Type*} [CommRing R] (k : ℕ) :
    (-1 : R) ^ k * (-1 : R) ^ k * (-1 : R) ^ k = (-1 : R) ^ k := by
  have h : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [h, one_mul]

private lemma ascPochhammer_eval_ne_zero_of_forall {K : Type*} [Field K] {c : K} (n : ℕ)
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

private lemma choose_mul_descFactorial_eq_factorial {n k : ℕ} (hk : k ≤ n) :
    n.descFactorial k * (n - k)! = n ! := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (k !)]
  exact Nat.choose_mul_factorial_mul_factorial hk

private lemma ascPochhammer_eval_natCast_add_one {K : Type*} [Field K] [CharZero K]
    (a k : ℕ) : (ascPochhammer K k).eval ((a : K) + 1) = ((a + k)! : K) / (a ! : K) := by
  rw [eq_div_iff (factorial_cast_ne_zero a), mul_comm]
  exact_mod_cast factorial_mul_ascPochhammer K a k

private lemma ascPochhammer_eval_neg_natCast_of_le {K : Type*} [Field K] [CharZero K]
    {a k : ℕ} (hka : k ≤ a) :
    (ascPochhammer K k).eval (-(a : K)) = (-1 : K) ^ k * ((a ! : K) / ((a - k)! : K)) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer K (a : K) k, descPochhammer_eval_eq_descFactorial]
  have hd : (a.descFactorial k : K) = (a ! : K) / ((a - k)! : K) := by
    rw [eq_div_iff (factorial_cast_ne_zero (a - k))]
    exact_mod_cast choose_mul_descFactorial_eq_factorial hka
  rw [hd]

private lemma choose_eq_factorial_div {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (hkn : k ≤ n) : (n.choose k : K) = (n ! : K) / ((k ! : K) * ((n - k)! : K)) := by
  rw [eq_div_iff (mul_ne_zero (factorial_cast_ne_zero k) (factorial_cast_ne_zero (n - k))),
    ← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn

/-- Branch `(T1)` (`\label{eq:tsumhard}`, `l.1691`): for `d + s ≤ n` and `n ≤ m`, the inner
`t`-sum evaluates to a terminating `₃F₂(1)` with upper parameters `-s, -(d + m - n), -d`. -/
theorem tSum_of_add_le {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    {m n d s : ℕ} (hds : d + s ≤ n) (hnm : n ≤ m) :
    ∑ t ∈ range (d + 1), (-1 : K) ^ t * (s.choose t : K) *
        ((m - s).choose (d - t + m - n) : K) * ((m - s).choose (d - t) : K) =
      ((m - s).choose (n - d - s) : K) * ((m - s).choose d : K) *
        Hypergeometric.generalized
          ![-(s : K), -((d : K) + m - n), -(d : K)]
          ![((m : K) - s - d + 1), ((n : K) - d - s + 1)] 1 := by
  have hf := @factorial_cast_ne_zero K _ _
  rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := d) (i₀ := 2) _ 1 (by simp),
    Hypergeometric.terminatingGeneralized_def, mul_sum]
  refine sum_congr rfl fun t ht ↦ ?_
  have htd : t ≤ d := Nat.lt_succ_iff.mp (mem_range.mp ht)
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one]
  by_cases hts : t ≤ s
  · have h1 : (ascPochhammer K t).eval (-(s : K)) =
        (-1 : K) ^ t * (t ! : K) * (s.choose t : K) := by
      have hr := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := K) s t
      rw [div_eq_iff (hf t)] at hr; linear_combination hr
    have h2 : (ascPochhammer K t).eval (-((d : K) + m - n)) =
        (-1 : K) ^ t * (((d + m - n)! : K) / ((d - t + m - n)! : K)) := by
      rw [show -((d : K) + m - n) = -((d + m - n : ℕ) : K) by
          rw [Nat.cast_sub (by omega), Nat.cast_add],
        ascPochhammer_eval_neg_natCast_of_le (by omega),
        show d + m - n - t = d - t + m - n by omega]
    have h4 : (ascPochhammer K t).eval ((m : K) - s - d + 1) =
        (((m - s - d + t)! : K) / ((m - s - d)! : K)) := by
      rw [show (m : K) - s - d + 1 = ((m - s - d : ℕ) : K) + 1 by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)],
        ascPochhammer_eval_natCast_add_one]
    have h5 : (ascPochhammer K t).eval ((n : K) - d - s + 1) =
        (((n - d - s + t)! : K) / ((n - d - s)! : K)) := by
      rw [show (n : K) - d - s + 1 = ((n - d - s : ℕ) : K) + 1 by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)],
        ascPochhammer_eval_natCast_add_one]
    rw [h1, h2, ascPochhammer_eval_neg_natCast_of_le htd, h4, h5,
      choose_eq_factorial_div (show d - t + m - n ≤ m - s by omega),
      choose_eq_factorial_div (show d - t ≤ m - s by omega),
      choose_eq_factorial_div (show n - d - s ≤ m - s by omega),
      choose_eq_factorial_div (show d ≤ m - s by omega),
      show m - s - (d - t + m - n) = n - d - s + t by omega,
      show m - s - (d - t) = m - s - d + t by omega,
      show m - s - (n - d - s) = d + m - n by omega]
    have hcube : (-1 : K) ^ t * (t ! : K) * (s.choose t : K) *
        ((-1 : K) ^ t * (((d + m - n)! : K) / ((d - t + m - n)! : K))) *
        ((-1 : K) ^ t * ((d ! : K) / ((d - t)! : K))) =
      (-1 : K) ^ t * (t ! : K) * (s.choose t : K) *
        (((d + m - n)! : K) / ((d - t + m - n)! : K)) * ((d ! : K) / ((d - t)! : K)) := by
      have hc := neg_one_pow_cube (R := K) t
      linear_combination (t ! : K) * (s.choose t : K) *
        (((d + m - n)! : K) / ((d - t + m - n)! : K)) * ((d ! : K) / ((d - t)! : K)) * hc
    rw [hcube]
    field_simp [hf (d - t + m - n), hf (n - d - s + t), hf (d - t), hf (m - s - d + t),
      hf (n - d - s), hf (d + m - n), hf d, hf (m - s - d), hf t]
  · have hlt : s < t := Nat.lt_of_not_ge hts
    rw [Nat.choose_eq_zero_of_lt hlt, ascPochhammer_eval_neg_natCast_of_lt hlt]; simp

/-- Branch `(T2)` (`\label{eq:tsumeasy}`, `l.1697`): for `d ≤ n`, `s ≤ n`, `n ≤ m`, and
`n ≤ d + s`, the inner `t`-sum equals a terminating `₃F₂(1)` with upper parameters
`s - n, d - n, s - m`. -/
theorem tSum_of_le_add {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    {m n d s : ℕ} (hdn : d ≤ n) (hsn : s ≤ n) (hnm : n ≤ m) (hnds : n ≤ d + s) :
    ∑ t ∈ range (d + 1), (-1 : K) ^ t * (s.choose t : K) *
        ((m - s).choose (d - t + m - n) : K) * ((m - s).choose (d - t) : K) =
      (-1 : K) ^ (d + s - n) * (s.choose (n - d) : K) * ((m - s).choose (n - s) : K) *
        Hypergeometric.generalized
          ![((s : K) - n), ((d : K) - n), ((s : K) - m)]
          ![((d : K) + s - n + 1), ((m : K) - n + 1)] 1 := by
  have hf := @factorial_cast_ne_zero K _ _
  have ha0 : (![((s : K) - n), ((d : K) - n), ((s : K) - m)] : Fin 3 → K) 0 =
      -((n - s : ℕ) : K) := by simp [Nat.cast_sub hsn]
  rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := n - s) (i₀ := 0) _ 1 ha0,
    Hypergeometric.terminatingGeneralized_def, mul_sum]
  have hrestrict :
      ∑ t ∈ range (d + 1), (-1 : K) ^ t * (s.choose t : K) *
          ((m - s).choose (d - t + m - n) : K) * ((m - s).choose (d - t) : K) =
        ∑ t ∈ Ico (d + s - n) (d + 1), (-1 : K) ^ t * (s.choose t : K) *
          ((m - s).choose (d - t + m - n) : K) * ((m - s).choose (d - t) : K) := by
    rw [range_eq_Ico, eq_comm]
    refine sum_subset (Ico_subset_Ico_left (by omega)) fun t ht hnot ↦ ?_
    rw [mem_Ico] at ht hnot
    rw [Nat.choose_eq_zero_of_lt (show m - s < d - t + m - n by omega)]; simp
  rw [hrestrict, sum_Ico_eq_sum_range, show d + 1 - (d + s - n) = n - s + 1 by omega]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkns : k ≤ n - s := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one]
  by_cases hknd : k ≤ n - d
  · have h1 : (ascPochhammer K k).eval ((s : K) - n) =
        (-1 : K) ^ k * (((n - s)! : K) / ((n - s - k)! : K)) := by
      rw [show (s : K) - n = -((n - s : ℕ) : K) by rw [Nat.cast_sub hsn]; ring,
        ascPochhammer_eval_neg_natCast_of_le hkns]
    have h2 : (ascPochhammer K k).eval ((d : K) - n) =
        (-1 : K) ^ k * (((n - d)! : K) / ((n - d - k)! : K)) := by
      rw [show (d : K) - n = -((n - d : ℕ) : K) by rw [Nat.cast_sub hdn]; ring,
        ascPochhammer_eval_neg_natCast_of_le hknd]
    have h3 : (ascPochhammer K k).eval ((s : K) - m) =
        (-1 : K) ^ k * (((m - s)! : K) / ((m - s - k)! : K)) := by
      rw [show (s : K) - m = -((m - s : ℕ) : K) by rw [Nat.cast_sub (hsn.trans hnm)]; ring,
        ascPochhammer_eval_neg_natCast_of_le (by omega)]
    have h4 : (ascPochhammer K k).eval ((d : K) + s - n + 1) =
        (((d + s - n + k)! : K) / ((d + s - n)! : K)) := by
      rw [show (d : K) + s - n + 1 = ((d + s - n : ℕ) : K) + 1 by
          rw [Nat.cast_sub hnds, Nat.cast_add], ascPochhammer_eval_natCast_add_one]
    have h5 : (ascPochhammer K k).eval ((m : K) - n + 1) =
        (((m - n + k)! : K) / ((m - n)! : K)) := by
      rw [show (m : K) - n + 1 = ((m - n : ℕ) : K) + 1 by rw [Nat.cast_sub hnm],
        ascPochhammer_eval_natCast_add_one]
    rw [h1, h2, h3, h4, h5,
      choose_eq_factorial_div (show d + s - n + k ≤ s by omega),
      choose_eq_factorial_div (show d - (d + s - n + k) + m - n ≤ m - s by omega),
      choose_eq_factorial_div (show d - (d + s - n + k) ≤ m - s by omega),
      choose_eq_factorial_div (show n - d ≤ s by omega),
      choose_eq_factorial_div (show n - s ≤ m - s by omega),
      show s - (d + s - n + k) = n - d - k by omega,
      show d - (d + s - n + k) + m - n = m - s - k by omega,
      show m - s - (m - s - k) = k by omega,
      show d - (d + s - n + k) = n - s - k by omega,
      show m - s - (n - s - k) = m - n + k by omega,
      show s - (n - d) = d + s - n by omega, show m - s - (n - s) = m - n by omega,
      pow_add (-1 : K) (d + s - n) k,
      show (-1 : K) ^ k * (((n - s)! : K) / ((n - s - k)! : K)) *
          ((-1 : K) ^ k * (((n - d)! : K) / ((n - d - k)! : K))) *
          ((-1 : K) ^ k * (((m - s)! : K) / ((m - s - k)! : K))) =
        ((-1 : K) ^ k * (-1 : K) ^ k * (-1 : K) ^ k) *
          (((n - s)! : K) / ((n - s - k)! : K)) * (((n - d)! : K) / ((n - d - k)! : K)) *
          (((m - s)! : K) / ((m - s - k)! : K)) by ring, neg_one_pow_cube]
    field_simp [hf (d + s - n + k), hf (n - d - k), hf (m - s - k), hf k, hf (n - s - k),
      hf (m - n + k), hf (n - d), hf (d + s - n), hf (n - s), hf (m - n)]
  · have hlt : n - d < k := Nat.lt_of_not_ge hknd
    rw [Nat.choose_eq_zero_of_lt (by omega), show (d : K) - n = -((n - d : ℕ) : K) by
        rw [Nat.cast_sub hdn]; ring, ascPochhammer_eval_neg_natCast_of_lt hlt]; simp

/-- **Andrews–Askey–Roy Cor. 3.3.5** (`\label{eq:rewritingT2}`, `l.1705`) for terminating
`₃F₂(1)` series over any characteristic-zero topological field `K`, proved by two applications of
`Hypergeometric.sheppard_terminating_3F2`. -/
theorem terminating_3F2_one_rewriting {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    (N : ℕ) (b c e f : K)
    (he : ∀ k < N, e + k ≠ 0) (hf : ∀ k < N, f + k ≠ 0)
    (hfb : ∀ k < N, f - b + k ≠ 0) (hefbc : ∀ k < N, e + f - b - c + k ≠ 0) :
    Hypergeometric.generalized ![-(N : K), b, c] ![e, f] 1 =
      ((ascPochhammer K N).eval (e + f - b - c) / (ascPochhammer K N).eval f) *
        Hypergeometric.generalized ![-(N : K), e - b, e - c] ![e, e + f - b - c] 1 := by
  rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := N) (i₀ := 0) _ 1 (by simp),
    ← Hypergeometric.terminatingGeneralized_eq_generalized (m := N) (i₀ := 0) _ 1 (by simp)]
  have hfn : (ascPochhammer K N).eval f ≠ 0 := ascPochhammer_eval_ne_zero_of_forall N hf
  have hfb_refl : ∀ k < N, 1 + b - f - N + k ≠ 0 := fun k hk hzero ↦ by
    have h := hfb (N - 1 - k) (by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at h
    exact h (by linear_combination -hzero)
  have hfb_ne : (ascPochhammer K N).eval (f - b) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall N hfb
  have hstep1 := Hypergeometric.sheppard_terminating_3F2 N b c e f he hf hfb_refl
  have hswap : (![-(N : K), b, e - c] : Fin 3 → K) ∘ Equiv.swap 1 2 = ![-(N : K), e - c, b] := by
    funext i; fin_cases i <;> rfl
  have hperm1 :
      Hypergeometric.terminatingGeneralized N ![-(N : K), b, e - c] ![e, 1 + b - f - N] 1 =
        Hypergeometric.terminatingGeneralized N ![-(N : K), e - c, b] ![e, 1 + b - f - N] 1 := by
    rw [← hswap, Hypergeometric.terminatingGeneralized_comp_perm_upper]
  have hEA2 : ∀ k < N, 1 + (e - c) - (1 + b - f - N) - N + k ≠ 0 := fun k hk ↦ by
    simpa [show 1 + (e - c) - (1 + b - f - N) - (N : K) + k = e + f - b - c + k by ring]
      using hefbc k hk
  have hstep2 := Hypergeometric.sheppard_terminating_3F2 N (e - c) b e (1 + b - f - N)
    he hfb_refl hEA2
  have hswap2 :
      (![-(N : K), e - c, e - b] : Fin 3 → K) ∘ Equiv.swap 1 2 = ![-(N : K), e - b, e - c] := by
    funext i; fin_cases i <;> rfl
  have hperm2 :
      Hypergeometric.terminatingGeneralized N ![-(N : K), e - c, e - b]
          ![e, 1 + (e - c) - (1 + b - f - N) - N] 1 =
        Hypergeometric.terminatingGeneralized N ![-(N : K), e - b, e - c]
          ![e, e + f - b - c] 1 := by
    rw [show 1 + (e - c) - (1 + b - f - N) - (N : K) = e + f - b - c by ring, ← hswap2,
      Hypergeometric.terminatingGeneralized_comp_perm_upper]
  have href1 : (ascPochhammer K N).eval (1 + b - f - N) =
      (-1 : K) ^ N * (ascPochhammer K N).eval (f - b) := by
    simpa [show (1 : K) - (f - b) - N = 1 + b - f - N by ring] using
      Hypergeometric.ascPochhammer_eval_one_sub_sub_nat (R := K) N (f - b)
  have href2 : (ascPochhammer K N).eval (1 + b - f - N - (e - c)) =
      (-1 : K) ^ N * (ascPochhammer K N).eval (e + f - b - c) := by
    simpa [show (1 : K) - (e + f - b - c) - N = 1 + b - f - N - (e - c) by ring] using
      Hypergeometric.ascPochhammer_eval_one_sub_sub_nat (R := K) N (e + f - b - c)
  rw [hperm1] at hstep1; rw [hperm2] at hstep2
  have hcomb :
      (ascPochhammer K N).eval (1 + b - f - N) * (ascPochhammer K N).eval f *
        Hypergeometric.terminatingGeneralized N ![-(N : K), b, c] ![e, f] 1 =
      (ascPochhammer K N).eval (f - b) * (ascPochhammer K N).eval (1 + b - f - N - (e - c)) *
        Hypergeometric.terminatingGeneralized N ![-(N : K), e - b, e - c]
          ![e, e + f - b - c] 1 := by
    calc (ascPochhammer K N).eval (1 + b - f - N) * (ascPochhammer K N).eval f *
          Hypergeometric.terminatingGeneralized N ![-(N : K), b, c] ![e, f] 1
        = (ascPochhammer K N).eval (1 + b - f - N) * ((ascPochhammer K N).eval (f - b) *
            Hypergeometric.terminatingGeneralized N ![-(N : K), e - c, b]
              ![e, 1 + b - f - N] 1) := by rw [mul_assoc, hstep1]
      _ = (ascPochhammer K N).eval (f - b) * ((ascPochhammer K N).eval (1 + b - f - N) *
            Hypergeometric.terminatingGeneralized N ![-(N : K), e - c, b]
              ![e, 1 + b - f - N] 1) := by ring
      _ = _ := by rw [hstep2]; ring
  rw [href1, href2] at hcomb
  have hcancel : (ascPochhammer K N).eval (f - b) * (-1 : K) ^ N ≠ 0 :=
    mul_ne_zero hfb_ne (pow_ne_zero N (by norm_num))
  rw [div_mul_eq_mul_div, eq_div_iff hfn, mul_comm _ ((ascPochhammer K N).eval f),
    ← mul_left_inj' hcancel]
  linear_combination hcomb

/-- Complex Gamma-ratio form of `\label{eq:rewritingT2}` (`l.1705`) for terminating `₃F₂(1)`. -/
theorem complex_terminating_3F2_one_rewriting (N : ℕ) (b c e f : ℂ)
    (he : ∀ k < N, e + k ≠ 0) (hf : ∀ k : ℕ, f ≠ -k)
    (hfb : ∀ k < N, f - b + k ≠ 0) (hefbc : ∀ k : ℕ, e + f - b - c ≠ -k) :
    Hypergeometric.generalized ![-(N : ℂ), b, c] ![e, f] 1 =
      (Complex.Gamma f * Complex.Gamma (e + f + N - b - c) /
          (Complex.Gamma (f + N) * Complex.Gamma (e + f - b - c))) *
        Hypergeometric.generalized ![-(N : ℂ), e - b, e - c] ![e, e + f - b - c] 1 := by
  have hf' : ∀ k < N, f + k ≠ 0 := fun k _ h ↦ hf k (by linear_combination h)
  have hefbc' : ∀ k < N, e + f - b - c + k ≠ 0 := fun k _ h ↦ hefbc k (by linear_combination h)
  rw [terminating_3F2_one_rewriting N b c e f he hf' hfb hefbc']
  have h1 := Complex.Gamma_add_nat_div_Gamma_eq (n := N) f hf
  have h2 := Complex.Gamma_add_nat_div_Gamma_eq (n := N) (e + f - b - c) hefbc
  have hGf : Complex.Gamma f ≠ 0 := Complex.Gamma_ne_zero hf
  have hGfN : Complex.Gamma (f + N) ≠ 0 := by
    have hm : Complex.Gamma (f + N) = (ascPochhammer ℂ N).eval f * Complex.Gamma f := by
      rw [← h1, div_mul_cancel₀ _ hGf]
    rw [hm]; exact mul_ne_zero (ascPochhammer_eval_ne_zero_of_forall N hf') hGf
  have hGefbc : Complex.Gamma (e + f - b - c) ≠ 0 := Complex.Gamma_ne_zero hefbc
  rw [← h1, ← h2, show e + f - b - c + N = e + f + N - b - c by ring]
  congr 1; field_simp [hGf, hGfN, hGefbc]

private lemma tSum_rhs_clear_denoms {K : Type*} [Field K] [CharZero K]
    {m n d s : ℕ} (hs : s ≤ n) (hn : n ≤ m) :
    (-1 : K) ^ ((d : ℤ) - n + s) * ((m - s).choose (n - s) : K) * (n.choose d : K) *
        (((s ! * (2 * m - s + 1)! : ℕ) : K) / ((n ! * (2 * m - n + 1)! : ℕ) : K)) *
        ∑ k ∈ range (n - s + 1),
          Hypergeometric.generalizedCoeff
            ![((s : K) - n), (2 * (m : K) - n - s + 1), ((m : K) - d + 1)]
            ![(2 * (m : K) - n + 2), ((m : K) - n + 1)] 1 k =
      ((-1 : K) ^ ((d : ℤ) - n + s) * (n.choose d : K) *
          ((s ! : K) / ((n ! : K) * ((n - s)! : K)))) *
        ∑ k ∈ range (n - s + 1), ((n - s).choose k : K) * (-1 : K) ^ k *
          (ascPochhammer K k).eval (2 * (m : K) - n - s + 1) *
          (ascPochhammer K k).eval ((m : K) - d + 1) *
          (ascPochhammer K (n - s - k)).eval ((m : K) - n + 1 + k) *
          (ascPochhammer K (n - s - k)).eval (2 * (m : K) - n + 2 + k) := by
  have hf := @factorial_cast_ne_zero K _ _
  have h2m_poch : ((2 * m - s + 1)! : K) =
      ((2 * m - n + 1)! : K) * (ascPochhammer K (n - s)).eval (2 * (m : K) - n + 2) := by
    rw [show 2 * (m : K) - n + 2 = ((2 * m - n + 1 : ℕ) : K) + 1 by
        push_cast [Nat.cast_sub (by omega : n ≤ 2 * m)]; ring,
      ascPochhammer_eval_natCast_add_one, show (2 * m - n + 1) + (n - s) = 2 * m - s + 1 by omega]
    field_simp [hf (2 * m - n + 1)]
  have hms_poch : ((m - s).choose (n - s) : K) =
      (ascPochhammer K (n - s)).eval ((m : K) - n + 1) / ((n - s)! : K) := by
    rw [show (m : K) - n + 1 = ((m - n : ℕ) : K) + 1 by rw [Nat.cast_sub hn],
      ascPochhammer_eval_natCast_add_one, choose_eq_factorial_div (show n - s ≤ m - s by omega),
      show m - n + (n - s) = m - s by omega, show m - s - (n - s) = m - n by omega]
    field_simp [hf (n - s), hf (m - n)]
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ n - s := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one]
  have hk_neg : (ascPochhammer K k).eval ((s : K) - n) =
      (-1 : K) ^ k * (k ! : K) * ((n - s).choose k : K) := by
    rw [show (s : K) - n = -((n - s : ℕ) : K) by rw [Nat.cast_sub hs]; ring]
    have hr := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := K) (n - s) k
    rw [div_eq_iff (hf k)] at hr; linear_combination hr
  have hsplit1 : (ascPochhammer K (n - s)).eval (2 * (m : K) - n + 2) =
      (ascPochhammer K k).eval (2 * (m : K) - n + 2) *
        (ascPochhammer K (n - s - k)).eval (2 * (m : K) - n + 2 + k) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkN, Hypergeometric.ascPochhammer_eval_add]
  have hsplit2 : (ascPochhammer K (n - s)).eval ((m : K) - n + 1) =
      (ascPochhammer K k).eval ((m : K) - n + 1) *
        (ascPochhammer K (n - s - k)).eval ((m : K) - n + 1 + k) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkN, Hypergeometric.ascPochhammer_eval_add]
  have hden1 : (ascPochhammer K k).eval (2 * (m : K) - n + 2) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall k fun j _ ↦ by
      rw [show 2 * (m : K) - n + 2 + j = ((2 * m - n + 2 + j : ℕ) : K) by
        push_cast [Nat.cast_sub (by omega : n ≤ 2 * m)]; ring]
      exact Nat.cast_ne_zero.mpr (by omega)
  have hden2 : (ascPochhammer K k).eval ((m : K) - n + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall k fun j _ ↦ by
      rw [show (m : K) - n + 1 + j = ((m - n + 1 + j : ℕ) : K) by
        push_cast [Nat.cast_sub hn]; ring]
      exact Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_mul, Nat.cast_mul, h2m_poch, hms_poch, hk_neg, hsplit1, hsplit2]
  set E1 := (ascPochhammer K k).eval (2 * (m : K) - n + 2)
  set E2 := (ascPochhammer K k).eval ((m : K) - n + 1)
  set E3 := (ascPochhammer K (n - s - k)).eval ((m : K) - n + 1 + k)
  set E4 := (ascPochhammer K (n - s - k)).eval (2 * (m : K) - n + 2 + k)
  set F1 := ((2 * m - n + 1)! : K)
  set Fns := ((n - s)! : K)
  have hF1 : F1 ≠ 0 := hf (2 * m - n + 1)
  have hFns : Fns ≠ 0 := hf (n - s)
  field_simp [hf n, hFns, hF1, hf k, hden1, hden2]

private lemma tSum_sheppard_collapse {K : Type*} [CommRing K] (m n d s : ℕ) :
    ∑ k ∈ range (n - s + 1), ((n - s).choose k : K) * (-1 : K) ^ k *
        (ascPochhammer K k).eval (2 * (m : K) - n - s + 1) *
        (ascPochhammer K k).eval ((m : K) - d + 1) *
        (ascPochhammer K (n - s - k)).eval ((m : K) - n + 1 + k) *
        (ascPochhammer K (n - s - k)).eval (2 * (m : K) - n + 2 + k) =
      ∑ k ∈ range (n - s + 1), ((n - s).choose k : K) * (-1 : K) ^ k *
        (ascPochhammer K k).eval ((d : K) - n) * (ascPochhammer K k).eval ((s : K) - m) *
        (ascPochhammer K (n - s - k)).eval ((m : K) - n + 1 + k) *
        (ascPochhammer K (n - s - k)).eval ((d : K) + s - n + 1 + k) := by
  let N := n - s
  rw [Hypergeometric.sheppard_terminating_3F2_sum N
      (2 * (m : K) - n - s + 1) ((m : K) - d + 1) ((m : K) - n + 1) (2 * (m : K) - n + 2),
    Hypergeometric.sheppard_terminating_3F2_sum N
      ((d : K) - n) ((s : K) - m) ((m : K) - n + 1) ((d : K) + s - n + 1)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show (m : K) - n + 1 - ((m : K) - d + 1) = (d : K) - n by ring,
    show (2 * (m : K) - n + 2) - (2 * (m : K) - n - s + 1) = (s : K) + 1 by ring,
    show (m : K) - n + 1 - ((s : K) - m) = 2 * (m : K) - n - s + 1 by ring,
    show (d : K) + s - n + 1 - ((d : K) - n) = (s : K) + 1 by ring]
  ring

/-- **Lemma `\label{lem:tSum}` (`(L1)`, `l.1552–1558`)**: for all `m n d s : ℕ` with `d ≤ n`,
`s ≤ n`, and `n ≤ m`,
`∑ t ≤ d, (-1)^t * C(s, t) * C(m - s, d - t + m - n) * C(m - s, d - t)` equals the shifted
`₃F₂(1)` expression, proved uniformly across both `n ≤ d + s` and `n ≥ d + s` via two
applications of `Hypergeometric.sheppard_terminating_3F2_sum`. -/
theorem tSum_eq {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    {m n d s : ℕ} (hd : d ≤ n) (hs : s ≤ n) (hn : n ≤ m) :
    ∑ t ∈ range (d + 1), (-1 : K) ^ t * (s.choose t : K) *
        ((m - s).choose (d - t + m - n) : K) * ((m - s).choose (d - t) : K) =
      (-1 : K) ^ ((d : ℤ) - n + s) * ((m - s).choose (n - s) : K) * (n.choose d : K) *
        (((s ! * (2 * m - s + 1)! : ℕ) : K) / ((n ! * (2 * m - n + 1)! : ℕ) : K)) *
        Hypergeometric.generalized
          ![((s : K) - n), (2 * (m : K) - n - s + 1), ((m : K) - d + 1)]
          ![(2 * (m : K) - n + 2), ((m : K) - n + 1)] 1 := by
  have hf := @factorial_cast_ne_zero K _ _
  let N := n - s
  have ha0 : (![((s : K) - n), (2 * (m : K) - n - s + 1), ((m : K) - d + 1)] : Fin 3 → K) 0 =
      -(N : K) := by simp [N, Nat.cast_sub hs]
  rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := N) (i₀ := 0) _ 1 ha0,
    Hypergeometric.terminatingGeneralized_def, tSum_rhs_clear_denoms hs hn,
    tSum_sheppard_collapse m n d s, mul_sum]
  have hlhs_filt :
      ∑ t ∈ range (d + 1), (-1 : K) ^ t * (s.choose t : K) *
          ((m - s).choose (d - t + m - n) : K) * ((m - s).choose (d - t) : K) =
        ∑ t ∈ (range (d + 1)).filter (fun t ↦ t ≤ s ∧ d + s ≤ t + n),
          (-1 : K) ^ t * (s.choose t : K) *
            ((m - s).choose (d - t + m - n) : K) * ((m - s).choose (d - t) : K) := by
    rw [eq_comm]
    refine sum_subset (filter_subset _ _) fun t ht hnot ↦ ?_
    rw [mem_filter] at hnot
    have htd : t ≤ d := Nat.lt_succ_iff.mp (mem_range.mp ht)
    by_cases hts : t ≤ s
    · have hlt : t + n < d + s := by by_contra hge; exact hnot ⟨ht, hts, by omega⟩
      rw [Nat.choose_eq_zero_of_lt (n := m - s) (k := d - t + m - n) (by omega)]; simp
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hts)]; simp
  have hrhs_filt :
      ∑ k ∈ range (N + 1),
          ((-1 : K) ^ ((d : ℤ) - n + s) * (n.choose d : K) *
            ((s ! : K) / ((n ! : K) * (N ! : K)))) *
            ((N.choose k : K) * (-1 : K) ^ k *
              (ascPochhammer K k).eval ((d : K) - n) * (ascPochhammer K k).eval ((s : K) - m) *
              (ascPochhammer K (N - k)).eval ((m : K) - n + 1 + k) *
              (ascPochhammer K (N - k)).eval ((d : K) + s - n + 1 + k)) =
        ∑ k ∈ (range (N + 1)).filter (fun k ↦ k ≤ n - d ∧ n ≤ k + d + s),
          ((-1 : K) ^ ((d : ℤ) - n + s) * (n.choose d : K) *
            ((s ! : K) / ((n ! : K) * (N ! : K)))) *
            ((N.choose k : K) * (-1 : K) ^ k *
              (ascPochhammer K k).eval ((d : K) - n) * (ascPochhammer K k).eval ((s : K) - m) *
              (ascPochhammer K (N - k)).eval ((m : K) - n + 1 + k) *
              (ascPochhammer K (N - k)).eval ((d : K) + s - n + 1 + k)) := by
    rw [eq_comm]
    refine sum_subset (filter_subset _ _) fun k hk hnot ↦ ?_
    rw [mem_filter] at hnot
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
    by_cases hknd : k ≤ n - d
    · have hlt : k + d + s < n := by by_contra hge; exact hnot ⟨hk, hknd, by omega⟩
      have hcast : ((n - d - s - k - 1 : ℕ) : K) + (d : K) + s + k + 1 = n := by
        exact_mod_cast (by omega : (n - d - s - k - 1) + d + s + k + 1 = n)
      rw [show (d : K) + s - n + 1 + k = -((n - d - s - k - 1 : ℕ) : K) by
          linear_combination hcast, ascPochhammer_eval_neg_natCast_of_lt (by omega)]; simp
    · rw [show (d : K) - n = -((n - d : ℕ) : K) by rw [Nat.cast_sub hd]; ring,
        ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_of_not_ge hknd)]; simp
  rw [hlhs_filt, hrhs_filt]
  refine sum_nbij' (fun t ↦ t + n - (d + s)) (fun k ↦ k + d + s - n)
    (fun t ht ↦ by rw [mem_filter, mem_range] at ht ⊢; omega)
    (fun k hk ↦ by rw [mem_filter, mem_range] at hk ⊢; omega)
    (fun t ht ↦ by rw [mem_filter, mem_range] at ht; omega)
    (fun k hk ↦ by rw [mem_filter, mem_range] at hk; omega) fun t ht ↦ ?_
  rw [mem_filter, mem_range] at ht
  set k := t + n - (d + s)
  have htd : t ≤ d := by omega
  have hts : t ≤ s := ht.2.1
  have hNk : N - k = d - t := by omega
  have hkeq : (k : K) = (t : K) + n - (d + s) := by
    rw [show k = t + n - (d + s) from rfl, Nat.cast_sub (by omega)]; push_cast; rfl
  have h1 : (ascPochhammer K k).eval ((d : K) - n) =
      (-1 : K) ^ k * (((n - d)! : K) / ((s - t)! : K)) := by
    rw [show (d : K) - n = -((n - d : ℕ) : K) by rw [Nat.cast_sub hd]; ring,
      ascPochhammer_eval_neg_natCast_of_le (by omega), show n - d - k = s - t by omega]
  have h2 : (ascPochhammer K k).eval ((s : K) - m) =
      (-1 : K) ^ k * (((m - s)! : K) / ((m - n + d - t)! : K)) := by
    rw [show (s : K) - m = -((m - s : ℕ) : K) by rw [Nat.cast_sub (hs.trans hn)]; ring,
      ascPochhammer_eval_neg_natCast_of_le (by omega), show m - s - k = m - n + d - t by omega]
  have h3 : (ascPochhammer K (N - k)).eval ((m : K) - n + 1 + k) =
      (((m - s)! : K) / ((m - s - (d - t))! : K)) := by
    have harg : (m : K) - n + 1 + k = ((m - s - (d - t) : ℕ) : K) + 1 := by
      rw [hkeq]
      push_cast [Nat.cast_sub (by omega : d - t ≤ m - s), Nat.cast_sub htd,
        Nat.cast_sub (hs.trans hn)]
      ring
    rw [hNk, harg, ascPochhammer_eval_natCast_add_one, Nat.sub_add_cancel (by omega)]
  have h4 : (ascPochhammer K (N - k)).eval ((d : K) + s - n + 1 + k) = ((d ! : K) / (t ! : K)) := by
    rw [hNk, show (d : K) + s - n + 1 + k = (t : K) + 1 by rw [hkeq]; ring,
      ascPochhammer_eval_natCast_add_one, Nat.add_sub_cancel' htd]
  have hsign : (-1 : K) ^ ((d : ℤ) - n + s) * (-1 : K) ^ k = (-1 : K) ^ t := by
    have hexp : ((d : ℤ) - n + s) + (k : ℤ) = (t : ℤ) := by omega
    rw [← zpow_natCast (-1 : K) k, ← zpow_add₀ (by norm_num : (-1 : K) ≠ 0), hexp, zpow_natCast]
  rw [h1, h2, h3, h4, choose_eq_factorial_div hts,
    choose_eq_factorial_div (show d - t + m - n ≤ m - s by omega),
    choose_eq_factorial_div (show d - t ≤ m - s by omega), choose_eq_factorial_div hd,
    choose_eq_factorial_div (show k ≤ N by omega), show d - t + m - n = m - n + d - t by omega,
    show m - s - (m - n + d - t) = k by omega, show N - k = d - t by omega]
  have hcube := neg_one_pow_cube (R := K) k
  rw [show (-1 : K) ^ ((d : ℤ) - n + s) * ((n ! : K) / ((d ! : K) * ((n - d)! : K))) *
        ((s ! : K) / ((n ! : K) * (N ! : K))) *
        (((N ! : K) / ((k ! : K) * ((d - t)! : K))) * (-1 : K) ^ k *
          ((-1 : K) ^ k * (((n - d)! : K) / ((s - t)! : K))) *
          ((-1 : K) ^ k * (((m - s)! : K) / ((m - n + d - t)! : K))) *
          (((m - s)! : K) / ((m - s - (d - t))! : K)) * ((d ! : K) / (t ! : K))) =
      ((-1 : K) ^ ((d : ℤ) - n + s) * ((-1 : K) ^ k * (-1 : K) ^ k * (-1 : K) ^ k)) *
        (((n ! : K) / ((d ! : K) * ((n - d)! : K))) * ((s ! : K) / ((n ! : K) * (N ! : K))) *
        (((N ! : K) / ((k ! : K) * ((d - t)! : K))) * (((n - d)! : K) / ((s - t)! : K)) *
        (((m - s)! : K) / ((m - n + d - t)! : K)) *
        (((m - s)! : K) / ((m - s - (d - t))! : K)) * ((d ! : K) / (t ! : K)))) by ring,
    hcube, hsign]
  field_simp [hf t, hf (s - t), hf k, hf (m - n + d - t), hf (d - t), hf (m - s - (d - t)),
    hf n, hf d, hf (n - d), hf N]

end Papers.arxiv_2312_12931

end
