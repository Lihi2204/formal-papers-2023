module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "Binomial Fibonacci sums from Chebyshev polynomials", arXiv:2308.04567,
   https://arxiv.org/abs/2308.04567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04567.ChebyshevTIdentities

/-!
# Further Binomial Fibonacci and Lucas Sums from $T_n(x)$

Formalization of the second half of Section 2 of Adegoke, Frontczak, and Goy (`arXiv:2308.04567`,
lines 445--693), deriving hyperbolic, shifted, difference, triple-index, and four-parameter
bivariate Fibonacci and Lucas binomial sum identities from `T_n(x)`.

## Main declarations

* `thm6_odd_p`, `cor7_vanishing`, `cor8_p_one`, `thm7_even_p`: hyperbolic `cosh (n * artanh ...)`
  identities and even/odd-index parity splitting for Fibonacci and Lucas sums.
* `eq_help_ch_id1`, `example5_fib_lucas`, `example6_inverse`, `example7_all`: symmetric and
  antisymmetric shifted Chebyshev sums and their inverse/triple-index specializations.
* `thm8_triple_index`, `thm9_lucas_fib_ratio`, `thm10_fib_diff`, `thm11_triple_double`:
  triple-index, ratio, difference, and `3p / 2p` Fibonacci/Lucas binomial sums.
* `lem3_fib`, `lem3_lucas`, `thm12_bivariate`, `example8_all`: complex radical `T_{2n}`
  evaluations and the four-parameter bivariate Fibonacci/Lucas identities with specializations.

## Source correspondence

* Section 2 (second half) of `main.tex` (lines 445--693):
  * Theorem 6 (`\label{thm.fepmhxp}`, `thm6_odd_p`), Corollaries 7--8 (`cor7_vanishing`,
    `cor8_p_one`), Theorem 9 (`thm7_even_p`).
  * `\label{help_ch_id1}` (`eq_help_ch_id1`), `\label{eq.e5fgbi7}` (`example5_fib_lucas`),
    Examples 6--7 (`example6_inverse`, `example7_all`).
  * Theorem 10 (`\label{thm.iq16bty}`, `thm8_triple_index`), Theorems 11--13
    (`thm9_lucas_fib_ratio`, `thm10_fib_diff`, `thm11_triple_double`).
  * Lemma 3 (`lem3_fib`, `lem3_lucas`), Theorem 14 (`\label{thm.awwyoac}`, `thm12_bivariate`),
    Example 8 (`example8_all`).

## Formalization Notes

* Theorems 6 and 9 (in `main.tex` notation: Theorem 6 `\label{thm.fepmhxp}` and line 484) require
  `0 < p` because for odd `n` and `p < 0`, `L_p < 0` (odd `p`) and `F_p < 0` (even `p`) negate
  the LHS while `cosh(...) > 0`.
* Example 7, line 543: the factor `((-1)^n ± 1)` omitted in the third display is restored.
-/

@[expose] public section

namespace Papers.arxiv_2308_04567

open Polynomial Polynomial.Chebyshev Finset

/-! ### Hyperbolic and parity-split Chebyshev evaluations -/

private lemma T_eval_neg_nat {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (T R n).eval (-x) = (-1 : R) ^ n * (T R n).eval x := by
  rw [T_eval_neg]
  rcases n.even_or_odd with hn_ev | hn_odd
  · rw [Int.negOnePow_even _ (by exact_mod_cast hn_ev), hn_ev.neg_one_pow]; simp
  · rw [Int.negOnePow_odd _ (by exact_mod_cast hn_odd), hn_odd.neg_one_pow]; simp

private lemma real_fib_two_mul (p : ℤ) :
    (Int.fib (2 * p) : ℝ) = (Int.fib p : ℝ) * (Int.lucas p : ℝ) := by
  rw [real_fib_eq (2 * p), real_fib_eq p, real_lucas_eq p, two_mul,
    zpow_add₀ alpha_ne_zero, zpow_add₀ beta_ne_zero]
  ring

private lemma thm6_waring_pair (p : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ range (n + 1), ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
        ((-4 / (Int.lucas p : ℝ)) * alpha ^ p) ^ k =
      (-1 : ℝ) ^ n * (T ℝ n).eval (√5 * (Int.fib p : ℝ) / (Int.lucas p : ℝ))) ∧
    (∑ k ∈ range (n + 1), ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
        ((-4 / (Int.lucas p : ℝ)) * beta ^ p) ^ k =
      (T ℝ n).eval (√5 * (Int.fib p : ℝ) / (Int.lucas p : ℝ))) := by
  have hL : (Int.lucas p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Int.lucas_ne_zero p)
  set x := √5 * (Int.fib p : ℝ) / (Int.lucas p : ℝ)
  have ha : (-4 / (Int.lucas p : ℝ)) * alpha ^ p = -2 * (1 - (-x)) := by
    have h := alpha_zpow_eq_half_lucas_add_fib p
    simp only [x]; field_simp [hL]; linarith
  have hb : (-4 / (Int.lucas p : ℝ)) * beta ^ p = -2 * (1 - x) := by
    have h := beta_zpow_eq_half_lucas_sub_fib p
    simp only [x]; field_simp [hL]; linarith
  have hA := waring_sum_one_sub hn (-x) ((-4 / (Int.lucas p : ℝ)) * alpha ^ p) ha
  have hB := waring_sum_one_sub hn x ((-4 / (Int.lucas p : ℝ)) * beta ^ p) hb
  rw [T_eval_neg_nat] at hA
  exact ⟨hA, hB⟩

/-- Hyperbolic `cosh (n artanh (2 / (√5 F_p)))` binomial sums for positive odd `p`, `1 ≤ n`, and
arbitrary shift `t : ℤ`. -/
theorem thm6_odd_p {p : ℤ} (hp_pos : 0 < p) (hp_odd : Odd p) {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    (∑ k ∈ range (n + 1), (-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * ((Int.lucas (p * k + t) : ℝ) / (Int.lucas p : ℝ) ^ k) =
      Real.cosh (n * Real.artanh (2 / (√5 * (Int.fib p : ℝ)))) *
        (if Even n then (Int.lucas t : ℝ) else -√5 * (Int.fib t : ℝ))) ∧
    (∑ k ∈ range (n + 1), (-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * ((Int.fib (p * k + t) : ℝ) / (Int.lucas p : ℝ) ^ k) =
      Real.cosh (n * Real.artanh (2 / (√5 * (Int.fib p : ℝ)))) *
        (if Even n then (Int.fib t : ℝ) else -(Int.lucas t : ℝ) / √5)) := by
  have hp := thm6_waring_pair p hn
  rw [lem2_odd hp_pos hp_odd n] at hp
  have hb := waring_binet_lucas_fib
    (fun k ↦ ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ))
    (-4 / (Int.lucas p : ℝ)) p t hp.1 hp.2
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rw [show ∑ k ∈ range (n + 1), (-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * ((Int.lucas (p * k + t) : ℝ) / (Int.lucas p : ℝ) ^ k) =
        ∑ k ∈ range (n + 1), ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (-4 / (Int.lucas p : ℝ)) ^ k * (Int.lucas (p * k + t) : ℝ) from
        sum_congr rfl fun k _ ↦ by rw [div_pow]; ring, hb.1]
    rcases n.even_or_odd with hn_ev | hn_od
    · simp only [hn_ev, ↓reduceIte, hn_ev.neg_one_pow, one_mul]
      rw [real_lucas_eq t]; ring
    · have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hn_od
      simp only [hnot, ↓reduceIte, hn_od.neg_one_pow, neg_one_mul]
      rw [real_fib_eq t]; field_simp [hs5]; ring
  · rw [show ∑ k ∈ range (n + 1), (-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * ((Int.fib (p * k + t) : ℝ) / (Int.lucas p : ℝ) ^ k) =
        ∑ k ∈ range (n + 1), ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (-4 / (Int.lucas p : ℝ)) ^ k * (Int.fib (p * k + t) : ℝ) from
        sum_congr rfl fun k _ ↦ by rw [div_pow]; ring, hb.2]
    rcases n.even_or_odd with hn_ev | hn_od
    · simp only [hn_ev, ↓reduceIte, hn_ev.neg_one_pow, one_mul]
      rw [real_fib_eq t]; ring
    · have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hn_od
      simp only [hnot, ↓reduceIte, hn_od.neg_one_pow, neg_one_mul]
      rw [real_lucas_eq t]; field_simp [hs5]; ring

/-- Vanishing of the `t = 0` Girard--Waring Lucas sum (`n` odd) and Fibonacci sum (`n` even) for
all integers `p : ℤ` and `1 ≤ n` (generalizing the odd-`p` case). -/
theorem cor7_vanishing (p : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (Odd n → ∑ k ∈ range (n + 1), (-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
      ((n + k).choose (n - k) : ℝ) * ((Int.lucas (p * k) : ℝ) / (Int.lucas p : ℝ) ^ k) = 0) ∧
    (Even n → ∑ k ∈ range (n + 1), (-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
      ((n + k).choose (n - k) : ℝ) * ((Int.fib (p * k) : ℝ) / (Int.lucas p : ℝ) ^ k) = 0) := by
  have hp := thm6_waring_pair p hn
  have hb := waring_binet_lucas_fib
    (fun k ↦ ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ))
    (-4 / (Int.lucas p : ℝ)) p 0 hp.1 hp.2
  simp only [add_zero, zpow_zero, one_mul] at hb
  refine ⟨fun hn_od ↦ ?_, fun hn_ev ↦ ?_⟩
  · rw [show ∑ k ∈ range (n + 1), (-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * ((Int.lucas (p * k) : ℝ) / (Int.lucas p : ℝ) ^ k) =
        ∑ k ∈ range (n + 1), ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (-4 / (Int.lucas p : ℝ)) ^ k * (Int.lucas (p * k) : ℝ) from
        sum_congr rfl fun k _ ↦ by rw [div_pow]; ring, hb.1, hn_od.neg_one_pow]
    ring
  · rw [show ∑ k ∈ range (n + 1), (-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * ((Int.fib (p * k) : ℝ) / (Int.lucas p : ℝ) ^ k) =
        ∑ k ∈ range (n + 1), ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (-4 / (Int.lucas p : ℝ)) ^ k * (Int.fib (p * k) : ℝ) from
        sum_congr rfl fun k _ ↦ by rw [div_pow]; ring, hb.2, hn_ev.neg_one_pow]
    ring

/-- Specialization of the odd-`p` hyperbolic Lucas/Fibonacci sum identities to `p = 1`. -/
theorem cor8_p_one {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    (∑ k ∈ range (n + 1), (-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.lucas ((k : ℤ) + t) : ℝ) =
      if Even n then (1 / 2 : ℝ) * (Int.lucas t : ℝ) * (Int.lucas (3 * n) : ℝ)
      else -(5 / 2 : ℝ) * (Int.fib t : ℝ) * (Int.fib (3 * n) : ℝ)) ∧
    (∑ k ∈ range (n + 1), (-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.fib ((k : ℤ) + t) : ℝ) =
      if Even n then (1 / 2 : ℝ) * (Int.fib t : ℝ) * (Int.lucas (3 * n) : ℝ)
      else -(1 / 2 : ℝ) * (Int.lucas t : ℝ) * (Int.fib (3 * n) : ℝ)) := by
  have h := thm6_odd_p (p := 1) (by omega) (by decide : Odd (1 : ℤ)) hn t
  have hl1 : (Int.lucas 1 : ℝ) = 1 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, Int.lucas_natCast, Nat.lucas_one]; norm_num
  have hf1 : (Int.fib 1 : ℝ) = 1 := by simp
  have hcosh : Real.cosh (n * Real.artanh (2 / (√5 * (Int.fib 1 : ℝ)))) =
      if Even n then (Int.lucas (3 * n) : ℝ) / 2 else √5 * (Int.fib (3 * n) : ℝ) / 2 := by
    have hlem := lem2_odd (p := 1) (by omega) (by decide : Odd (1 : ℤ)) n
    rw [hl1, hf1, mul_one, div_one] at hlem
    rw [hf1, mul_one, ← hlem, (lem1_specializations n).2.2]
  simp only [one_mul, hl1, one_pow, div_one, hcosh] at h
  have hs5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_ne : (√5 : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rw [h.1]; rcases n.even_or_odd with he | ho
    · simp only [he, ↓reduceIte]; ring
    · have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr ho
      simp only [hnot, ↓reduceIte]; linear_combination (-((Int.fib (3 * n) : ℝ) *
        (Int.fib t : ℝ) / 2)) * hs5
  · rw [h.2]; rcases n.even_or_odd with he | ho
    · simp only [he, ↓reduceIte]; ring
    · have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr ho
      simp only [hnot, ↓reduceIte]; field_simp [hs5_ne]

private lemma sum_range_split_parity (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (n + 1), f j =
      ∑ k ∈ range (n / 2 + 1), (f (2 * k) + if 2 * k + 1 ≤ n then f (2 * k + 1) else 0) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    rcases m.even_or_odd with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [show (r + r + 1) / 2 = r by omega, show (r + r) / 2 = r by omega,
        sum_range_succ, sum_range_succ]
      have hmid : ∑ k ∈ range r, (f (2 * k) + if 2 * k + 1 ≤ r + r then f (2 * k + 1) else 0) =
          ∑ k ∈ range r, (f (2 * k) + if 2 * k + 1 ≤ r + r + 1 then f (2 * k + 1) else 0) :=
        sum_congr rfl fun k hk ↦ by
          have hk' : k < r := mem_range.mp hk
          have h1 : 2 * k + 1 ≤ r + r := by omega
          have h2 : 2 * k + 1 ≤ r + r + 1 := by omega
          simp only [h1, h2, ↓reduceIte]
      rw [hmid]
      have hno : ¬ (2 * r + 1 ≤ r + r) := by omega
      have hyes : 2 * r + 1 ≤ r + r + 1 := by omega
      rw [show 2 * r = r + r by ring] at hno hyes ⊢
      simp only [hno, ↓reduceIte, hyes]; ring
    · rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega, show (2 * r + 1) / 2 = r by omega,
        sum_range_succ (n := r + 1)]
      have hmid : ∑ k ∈ range (r + 1),
            (f (2 * k) + if 2 * k + 1 ≤ 2 * r + 1 then f (2 * k + 1) else 0) =
          ∑ k ∈ range (r + 1),
            (f (2 * k) + if 2 * k + 1 ≤ 2 * r + 1 + 1 then f (2 * k + 1) else 0) :=
        sum_congr rfl fun k hk ↦ by
          have hk' : k < r + 1 := mem_range.mp hk
          have h1 : 2 * k + 1 ≤ 2 * r + 1 := by omega
          have h2 : 2 * k + 1 ≤ 2 * r + 1 + 1 := by omega
          simp only [h1, h2, ↓reduceIte]
      have hno : ¬ (2 * r + 1 + 1 + 1 ≤ 2 * r + 1 + 1) := by omega
      rw [hmid, show 2 * (r + 1) = 2 * r + 1 + 1 by ring]
      simp only [hno, ↓reduceIte, add_zero]

/-- Even-positive-`p` parity-split hyperbolic binomial sums for `1 ≤ n` and arbitrary `t : ℤ`. -/
theorem thm7_even_p {p : ℤ} (hp_pos : 0 < p) (hp_even : Even p) {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    (∑ k ∈ range (n / 2 + 1), (16 / (5 * (Int.fib p : ℝ) ^ 2)) ^ k *
        (((n + 2 * k).choose (n - 2 * k) : ℝ) * (Int.lucas (2 * p * k + t) : ℝ) /
            ((n : ℝ) + 2 * k) -
          if 2 * k + 1 ≤ n then
            (4 / (Int.fib p : ℝ)) * ((n + (2 * k + 1)).choose (n - (2 * k + 1)) : ℝ) *
              (Int.fib (p * (2 * k + 1) + t) : ℝ) / ((n : ℝ) + 2 * k + 1)
          else 0) =
      (1 / (n : ℝ)) * Real.cosh (n * Real.artanh (2 / (Int.lucas p : ℝ))) *
        (if Even n then (Int.lucas t : ℝ) else -√5 * (Int.fib t : ℝ))) ∧
    (∑ k ∈ range (n / 2 + 1), (16 / (5 * (Int.fib p : ℝ) ^ 2)) ^ k *
        (((n + 2 * k).choose (n - 2 * k) : ℝ) * (Int.fib (2 * p * k + t) : ℝ) /
            ((n : ℝ) + 2 * k) -
          if 2 * k + 1 ≤ n then
            (4 / (5 * (Int.fib p : ℝ))) * ((n + (2 * k + 1)).choose (n - (2 * k + 1)) : ℝ) *
              (Int.lucas (p * (2 * k + 1) + t) : ℝ) / ((n : ℝ) + 2 * k + 1)
          else 0) =
      (1 / (√5 * (n : ℝ))) * Real.cosh (n * Real.artanh (2 / (Int.lucas p : ℝ))) *
        (if Even n then √5 * (Int.fib t : ℝ) else -(Int.lucas t : ℝ))) := by
  have hFp : (Int.fib p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hp_pos.ne')
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  have hs5_2 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hden : √5 * (Int.fib p : ℝ) ≠ 0 := by positivity
  set x := (Int.lucas p : ℝ) / (√5 * (Int.fib p : ℝ))
  set y := 4 / (√5 * (Int.fib p : ℝ))
  have ha : -y * alpha ^ p = -2 * (1 - (-x)) := by
    have h := alpha_zpow_eq_half_lucas_add_fib p
    simp only [x, y]; field_simp [hden]; linarith
  have hb : y * beta ^ p = -2 * (1 - x) := by
    have h := beta_zpow_eq_half_lucas_sub_fib p
    simp only [x, y]; field_simp [hden]; linarith
  have hA := waring_sum_one_sub hn (-x) (-y * alpha ^ p) ha
  have hB := waring_sum_one_sub hn x (y * beta ^ p) hb
  rw [T_eval_neg_nat] at hA
  rw [lem2_even hp_pos hp_even n] at hA hB
  set C := Real.cosh (n * Real.artanh (2 / (Int.lucas p : ℝ)))
  have hA' := congrArg (alpha ^ t * ·) hA
  have hB' := congrArg (beta ^ t * ·) hB
  rw [mul_sum] at hA' hB'
  have hy2 : y ^ 2 = 16 / (5 * (Int.fib p : ℝ) ^ 2) := by
    simp only [y]; rw [div_pow, mul_pow, hs5_2]; ring
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  let term : ℕ → ℝ := fun j ↦ ((n : ℝ) / ((n : ℝ) + j)) * ((n + j).choose (n - j) : ℝ) * y ^ j
  have ha_step : ∀ j : ℕ, alpha ^ t * (alpha ^ p) ^ j = alpha ^ (p * j + t) := fun j ↦ by
    rw [← zpow_natCast (alpha ^ p) j, ← zpow_mul, ← zpow_add₀ alpha_ne_zero]; ring_nf
  have hb_step : ∀ j : ℕ, beta ^ t * (beta ^ p) ^ j = beta ^ (p * j + t) := fun j ↦ by
    rw [← zpow_natCast (beta ^ p) j, ← zpow_mul, ← zpow_add₀ beta_ne_zero]; ring_nf
  have htermL : ∀ j : ℕ,
      term j * ((-1 : ℝ) ^ j * alpha ^ (p * j + t) + beta ^ (p * j + t)) =
      term j * (if Even j then (Int.lucas (p * j + t) : ℝ)
        else -√5 * (Int.fib (p * j + t) : ℝ)) := fun j ↦ by
    rcases j.even_or_odd with he | ho
    · simp only [he, ↓reduceIte, he.neg_one_pow, one_mul, real_lucas_eq]
    · have hnot : ¬ Even j := Nat.not_even_iff_odd.mpr ho
      simp only [hnot, ↓reduceIte, ho.neg_one_pow, real_fib_eq]; field_simp [hs5]; ring
  have htermF : ∀ j : ℕ,
      term j * ((-1 : ℝ) ^ j * alpha ^ (p * j + t) - beta ^ (p * j + t)) =
      term j * (if Even j then √5 * (Int.fib (p * j + t) : ℝ)
        else -(Int.lucas (p * j + t) : ℝ)) := fun j ↦ by
    rcases j.even_or_odd with he | ho
    · simp only [he, ↓reduceIte, he.neg_one_pow, one_mul, real_fib_eq]; field_simp [hs5]
    · have hnot : ¬ Even j := Nat.not_even_iff_odd.mpr ho
      simp only [hnot, ↓reduceIte, ho.neg_one_pow, real_lucas_eq]; ring
  have hA_eq : ∑ j ∈ range (n + 1), term j * (-1 : ℝ) ^ j * alpha ^ (p * j + t) =
      alpha ^ t * ((-1 : ℝ) ^ n * C) := by
    rw [← hA']; refine sum_congr rfl fun j _ ↦ ?_
    rw [show -y * alpha ^ p = (-1 : ℝ) * y * alpha ^ p by ring, mul_pow, mul_pow, ← ha_step j]
    simp only [term]; ring
  have hB_eq : ∑ j ∈ range (n + 1), term j * beta ^ (p * j + t) = beta ^ t * C := by
    rw [← hB']; refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, ← hb_step j]; simp only [term]; ring
  have hL_sum := congrArg ((n : ℝ)⁻¹ * ·) (congrArg₂ (· + ·) hA_eq hB_eq)
  have hF_sum := congrArg ((√5 * (n : ℝ))⁻¹ * ·) (congrArg₂ (· - ·) hA_eq hB_eq)
  rw [← sum_add_distrib, show ∑ j ∈ range (n + 1),
      (term j * (-1 : ℝ) ^ j * alpha ^ (p * j + t) + term j * beta ^ (p * j + t)) =
      ∑ j ∈ range (n + 1), term j * (if Even j then (Int.lucas (p * j + t) : ℝ)
        else -√5 * (Int.fib (p * j + t) : ℝ)) from sum_congr rfl fun j _ ↦ by
      rw [← htermL j]; ring, sum_range_split_parity, mul_sum] at hL_sum
  rw [← sum_sub_distrib, show ∑ j ∈ range (n + 1),
      (term j * (-1 : ℝ) ^ j * alpha ^ (p * j + t) - term j * beta ^ (p * j + t)) =
      ∑ j ∈ range (n + 1), term j * (if Even j then √5 * (Int.fib (p * j + t) : ℝ)
        else -(Int.lucas (p * j + t) : ℝ)) from sum_congr rfl fun j _ ↦ by
      rw [← htermF j]; ring, sum_range_split_parity, mul_sum] at hF_sum
  refine ⟨?_, ?_⟩
  · rw [show (1 / (n : ℝ)) * C * (if Even n then (Int.lucas t : ℝ) else -√5 * (Int.fib t : ℝ)) =
        (n : ℝ)⁻¹ * (alpha ^ t * ((-1 : ℝ) ^ n * C) + beta ^ t * C) by
      rcases n.even_or_odd with he | ho
      · simp only [he, ↓reduceIte, he.neg_one_pow, one_mul, real_lucas_eq]; ring
      · have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr ho
        simp only [hnot, ↓reduceIte, ho.neg_one_pow, real_fib_eq]; field_simp [hs5, hn_ne]; ring,
      ← hL_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have he2 : Even (2 * k) := ⟨k, by ring⟩
    have ho2 : ¬ Even (2 * k + 1) := by intro ⟨r, hr⟩; omega
    simp only [term, he2, ho2, ↓reduceIte, pow_succ]
    rw [pow_mul y 2 k, hy2]
    split_ifs <;> push_cast
    · rw [show p * ((2 : ℤ) * k) + t = 2 * p * k + t by ring,
        show p * ((2 : ℤ) * k + 1) + t = p * (2 * k + 1) + t by ring]
      simp only [y]; field_simp [hn_ne, hs5, hFp]; ring
    · rw [show p * ((2 : ℤ) * k) + t = 2 * p * k + t by ring]; field_simp [hn_ne]; ring
  · rw [show (1 / (√5 * (n : ℝ))) * C *
          (if Even n then √5 * (Int.fib t : ℝ) else -(Int.lucas t : ℝ)) =
        (√5 * (n : ℝ))⁻¹ * (alpha ^ t * ((-1 : ℝ) ^ n * C) - beta ^ t * C) by
      rcases n.even_or_odd with he | ho
      · simp only [he, ↓reduceIte, he.neg_one_pow, one_mul, real_fib_eq]
        field_simp [hs5, hn_ne]
      · have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr ho
        simp only [hnot, ↓reduceIte, ho.neg_one_pow, real_lucas_eq]; field_simp [hs5, hn_ne]; ring,
      ← hF_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have he2 : Even (2 * k) := ⟨k, by ring⟩
    have ho2 : ¬ Even (2 * k + 1) := by intro ⟨r, hr⟩; omega
    simp only [term, he2, ho2, ↓reduceIte, pow_succ]
    rw [pow_mul y 2 k, hy2]
    split_ifs <;> push_cast
    · rw [show p * ((2 : ℤ) * k) + t = 2 * p * k + t by ring,
        show p * ((2 : ℤ) * k + 1) + t = p * (2 * k + 1) + t by ring]
      simp only [y]; field_simp [hn_ne, hs5, hFp]; rw [hs5_2]; ring
    · rw [show p * ((2 : ℤ) * k) + t = 2 * p * k + t by ring]; field_simp [hn_ne, hs5]; ring

/-! ### Symmetric and antisymmetric shifted Chebyshev evaluations -/

/-- Symmetric and antisymmetric shifted Chebyshev sum for `(1 + x)^k ∓ (1 - x)^k`: for `1 ≤ n`
and `x : ℝ`. -/
theorem eq_help_ch_id1 {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (∑ k ∈ range (n + 1), (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * ((1 + x) ^ k - (1 - x) ^ k) =
      ((-1 : ℝ) ^ n - 1) * (T ℝ n).eval x) ∧
    (∑ k ∈ range (n + 1), (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * ((1 + x) ^ k + (1 - x) ^ k) =
      ((-1 : ℝ) ^ n + 1) * (T ℝ n).eval x) := by
  have h := sum_neg_two_pow_waring_chebT (R := ℝ) hn x
  refine ⟨?_, ?_⟩
  · have hs := congrArg₂ (· - ·) h.2 h.1
    rw [← sum_sub_distrib] at hs
    rw [show ((-1 : ℝ) ^ n - 1) * (T ℝ n).eval x =
        (-1 : ℝ) ^ n * (T ℝ n).eval x - (T ℝ n).eval x by ring, ← hs]
    exact sum_congr rfl fun k _ ↦ by ring
  · have ha := congrArg₂ (· + ·) h.2 h.1
    rw [← sum_add_distrib] at ha
    rw [show ((-1 : ℝ) ^ n + 1) * (T ℝ n).eval x =
        (-1 : ℝ) ^ n * (T ℝ n).eval x + (T ℝ n).eval x by ring, ← ha]
    exact sum_congr rfl fun k _ ↦ by ring

/-- Alternating Girard--Waring evaluations of `F_{3k}` and `L_{3k}` for `1 ≤ n`. -/
theorem example5_fib_lucas {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Icc 1 n, (-1 : ℝ) ^ (k - 1) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.fib (3 * k) : ℝ) =
      (1 - (-1 : ℝ) ^ n) / 2 * (Int.fib n : ℝ)) ∧
    (∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.lucas (3 * k) : ℝ) =
      (1 + (-1 : ℝ) ^ n) / 2 * (Int.lucas n : ℝ)) := by
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  have hs5_2 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_3 : (√5 : ℝ) ^ 3 = 5 * √5 := by rw [pow_succ, hs5_2]
  have h1 := eq_help_ch_id1 hn (√5 / 2)
  have hT := (lem1_specializations n).2.1
  have ha : -2 * (1 + √5 / 2) = -(alpha ^ (3 : ℕ)) := by
    rw [alpha_def]; ring_nf; rw [hs5_3, hs5_2]; ring
  have hb : -2 * (1 - √5 / 2) = -(beta ^ (3 : ℕ)) := by
    rw [beta_def]; ring_nf; rw [hs5_3, hs5_2]; ring
  refine ⟨?_, ?_⟩
  · have h := congrArg (· / √5) h1.1
    rw [div_eq_mul_inv, sum_mul] at h; simp_rw [← div_eq_mul_inv] at h
    have hsum : ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * (Int.fib (3 * k) : ℝ) =
        ((-1 : ℝ) ^ n - 1) * (T ℝ n).eval (√5 / 2) / √5 := by
      rw [← h]; refine sum_congr rfl fun k _ ↦ ?_
      rw [show (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
            ((n + k).choose (n - k) : ℝ) * ((1 + √5 / 2) ^ k - (1 - √5 / 2) ^ k) / √5 =
          ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
            ((-2 * (1 + √5 / 2)) ^ k - (-2 * (1 - √5 / 2)) ^ k) / √5 by
          simp only [mul_pow]; ring, ha, hb, neg_pow (alpha ^ (3 : ℕ)) k,
        neg_pow (beta ^ (3 : ℕ)) k,
        show (alpha ^ (3 : ℕ)) ^ k = alpha ^ (3 * (k : ℤ)) by rw [← pow_mul, ← zpow_natCast]; simp,
        show (beta ^ (3 : ℕ)) ^ k = beta ^ (3 * (k : ℤ)) by rw [← pow_mul, ← zpow_natCast]; simp,
        real_fib_eq (3 * (k : ℤ))]; field_simp [hs5]
    have hIco : Ico 1 (n + 1) = Icc 1 n := by ext k; simp
    have hsplit : ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * (Int.fib (3 * k) : ℝ) =
        -(∑ k ∈ Icc 1 n, (-1 : ℝ) ^ (k - 1) * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * (Int.fib (3 * k) : ℝ)) := by
      rw [sum_range_eq_add_Ico _ (by omega : 0 < n + 1), hIco]
      simp only [Nat.cast_zero, mul_zero, Int.fib_zero, Int.cast_zero, zero_add]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun k hk ↦ ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt (mem_Icc.mp hk).1)
      simp only [Nat.add_sub_cancel, pow_succ]; ring
    rw [hsplit, hT] at hsum
    rcases n.even_or_odd with he | ho
    · simp only [he, ↓reduceIte, he.neg_one_pow] at hsum ⊢
      rw [sub_self, zero_mul, zero_div] at hsum; linarith
    · have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr ho
      simp only [hnot, ↓reduceIte, ho.neg_one_pow] at hsum ⊢
      have hR : ((-1 - 1 : ℝ) * (√5 * (Int.fib n : ℝ) / 2) / √5) = -(Int.fib n : ℝ) := by
        field_simp [hs5]; ring
      rw [hR] at hsum; linarith
  · have hsum : ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * (Int.lucas (3 * k) : ℝ) =
        ((-1 : ℝ) ^ n + 1) * (T ℝ n).eval (√5 / 2) := by
      rw [← h1.2]; refine sum_congr rfl fun k _ ↦ ?_
      rw [show (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
            ((1 + √5 / 2) ^ k + (1 - √5 / 2) ^ k) =
          ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
            ((-2 * (1 + √5 / 2)) ^ k + (-2 * (1 - √5 / 2)) ^ k) by
          simp only [mul_pow]; ring, ha, hb, neg_pow (alpha ^ (3 : ℕ)) k,
        neg_pow (beta ^ (3 : ℕ)) k,
        show (alpha ^ (3 : ℕ)) ^ k = alpha ^ (3 * (k : ℤ)) by rw [← pow_mul, ← zpow_natCast]; simp,
        show (beta ^ (3 : ℕ)) ^ k = beta ^ (3 * (k : ℤ)) by rw [← pow_mul, ← zpow_natCast]; simp,
        real_lucas_eq (3 * (k : ℤ))]; ring
    rw [hsum, hT]
    rcases n.even_or_odd with he | ho
    · simp only [he, ↓reduceIte, he.neg_one_pow]; ring
    · have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr ho
      simp only [hnot, ↓reduceIte, ho.neg_one_pow]; ring

/-- Inverse Girard--Waring evaluations of `F_k` and `L_k` weighted by `(-4)^k` for `1 ≤ n`. -/
theorem example6_inverse {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Icc 1 n, (-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.fib k : ℝ) =
      ((-1 : ℝ) ^ n - 1) / 2 * (Int.fib (3 * n) : ℝ)) ∧
    (∑ k ∈ range (n + 1), (-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.lucas k : ℝ) =
      (1 + (-1 : ℝ) ^ n) / 2 * (Int.lucas (3 * n) : ℝ)) := by
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  have h1 := eq_help_ch_id1 hn (-√5)
  have hT := (lem1_specializations n).2.2
  rw [T_eval_neg_nat, hT] at h1
  have ha : -2 * (1 + -√5) = -4 * beta := by rw [beta_def]; ring
  have hb : -2 * (1 - -√5) = -4 * alpha := by rw [alpha_def]; ring
  refine ⟨?_, ?_⟩
  · have h := congrArg (· / √5) h1.1
    rw [div_eq_mul_inv, sum_mul] at h; simp_rw [← div_eq_mul_inv] at h
    have hsum : ∑ k ∈ range (n + 1), (-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * (Int.fib k : ℝ) =
        -((-1 : ℝ) ^ n - 1) * ((-1 : ℝ) ^ n *
          (if Even n then (Int.lucas (3 * n) : ℝ) / 2
            else √5 * (Int.fib (3 * n) : ℝ) / 2)) / √5 := by
      have hneg := congrArg Neg.neg h
      rw [← sum_neg_distrib] at hneg
      rw [show -((-1 : ℝ) ^ n - 1) * ((-1 : ℝ) ^ n *
            (if Even n then (Int.lucas (3 * n) : ℝ) / 2
              else √5 * (Int.fib (3 * n) : ℝ) / 2)) / √5 =
          -((((-1 : ℝ) ^ n - 1) * ((-1 : ℝ) ^ n *
            (if Even n then (Int.lucas (3 * n) : ℝ) / 2
              else √5 * (Int.fib (3 * n) : ℝ) / 2))) / √5) by ring, ← hneg]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [show -((-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
            ((n + k).choose (n - k) : ℝ) * ((1 + -√5) ^ k - (1 - -√5) ^ k) / √5) =
          ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
            ((-2 * (1 - -√5)) ^ k - (-2 * (1 + -√5)) ^ k) / √5 by
          simp only [mul_pow]; ring, ha, hb, mul_pow, mul_pow,
        show alpha ^ k = alpha ^ (k : ℤ) from (zpow_natCast alpha k).symm,
        show beta ^ k = beta ^ (k : ℤ) from (zpow_natCast beta k).symm,
        real_fib_eq (k : ℤ)]; field_simp [hs5]
    have hIco : Ico 1 (n + 1) = Icc 1 n := by ext k; simp
    rw [sum_range_eq_add_Ico _ (by omega : 0 < n + 1), hIco] at hsum
    simp only [Nat.cast_zero, Int.fib_zero, Int.cast_zero, mul_zero, zero_add] at hsum
    rw [hsum]
    rcases n.even_or_odd with he | ho
    · simp only [he, ↓reduceIte, he.neg_one_pow]; ring
    · have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr ho
      simp only [hnot, ↓reduceIte, ho.neg_one_pow]; field_simp [hs5]
  · have hsum : ∑ k ∈ range (n + 1), (-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * (Int.lucas k : ℝ) =
        ((-1 : ℝ) ^ n + 1) * ((-1 : ℝ) ^ n *
          (if Even n then (Int.lucas (3 * n) : ℝ) / 2 else √5 * (Int.fib (3 * n) : ℝ) / 2)) := by
      rw [← h1.2]; refine sum_congr rfl fun k _ ↦ ?_
      rw [show (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
            ((1 + -√5) ^ k + (1 - -√5) ^ k) =
          ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
            ((-2 * (1 - -√5)) ^ k + (-2 * (1 + -√5)) ^ k) by
          simp only [mul_pow]; ring, ha, hb, mul_pow, mul_pow,
        show alpha ^ k = alpha ^ (k : ℤ) from (zpow_natCast alpha k).symm,
        show beta ^ k = beta ^ (k : ℤ) from (zpow_natCast beta k).symm,
        real_lucas_eq (k : ℤ)]; ring
    rw [hsum]
    rcases n.even_or_odd with he | ho
    · simp only [he, ↓reduceIte, he.neg_one_pow]; ring
    · have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr ho
      simp only [hnot, ↓reduceIte, ho.neg_one_pow]; ring

/-- Sums of `L_{2k} ± (-1)^k L_k` and `F_{2k} ± (-1)^k F_k` weighted by `(-4)^k` (with the
`((-1)^n ± 1)` parity factor), together with `(-4/3)^k`-weighted `T_n(√5 / 3)` evaluations. -/
theorem example7_all {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ range (n + 1), (-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) *
        ((Int.lucas (2 * k) : ℝ) + (-1 : ℝ) ^ k * (Int.lucas k : ℝ)) =
      ((-1 : ℝ) ^ n + 1) * ((T ℝ n).eval (alpha ^ 3) + (T ℝ n).eval (beta ^ 3))) ∧
    (∑ k ∈ range (n + 1), (-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) *
        ((Int.lucas (2 * k) : ℝ) - (-1 : ℝ) ^ k * (Int.lucas k : ℝ)) =
      ((-1 : ℝ) ^ n - 1) * ((T ℝ n).eval (alpha ^ 3) + (T ℝ n).eval (beta ^ 3))) ∧
    ((T ℝ n).eval (alpha ^ 3) + (T ℝ n).eval (beta ^ 3) =
      ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℝ) * (4 : ℝ) ^ k *
        (Int.lucas (3 * ((n : ℤ) - k)) : ℝ)) ∧
    (∑ k ∈ range (n + 1), (-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * ((Int.fib (2 * k) : ℝ) + (-1 : ℝ) ^ k * (Int.fib k : ℝ)) =
      (((-1 : ℝ) ^ n + 1) / √5) * ((T ℝ n).eval (alpha ^ 3) - (T ℝ n).eval (beta ^ 3))) ∧
    (∑ k ∈ range (n + 1), (-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * ((Int.fib (2 * k) : ℝ) - (-1 : ℝ) ^ k * (Int.fib k : ℝ)) =
      (((-1 : ℝ) ^ n - 1) / √5) * ((T ℝ n).eval (alpha ^ 3) - (T ℝ n).eval (beta ^ 3))) ∧
    (((T ℝ n).eval (alpha ^ 3) - (T ℝ n).eval (beta ^ 3)) / √5 =
      ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℝ) * (4 : ℝ) ^ k *
        (Int.fib (3 * ((n : ℤ) - k)) : ℝ)) ∧
    (∑ k ∈ range (n + 1), (-4 / 3 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.lucas (2 * k) : ℝ) =
      ((-1 : ℝ) ^ n + 1) * (T ℝ n).eval (√5 / 3)) ∧
    (∑ k ∈ range (n + 1), (-4 / 3 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.fib (2 * k) : ℝ) =
      (((-1 : ℝ) ^ n - 1) / √5) * (T ℝ n).eval (√5 / 3)) := by
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  have hA := eq_help_ch_id1 hn (alpha ^ 3)
  have hB := eq_help_ch_id1 hn (beta ^ 3)
  have ha3 : alpha ^ 3 = 2 * alpha + 1 := by linear_combination (alpha + 1) * alpha_sq
  have hb3 : beta ^ 3 = 2 * beta + 1 := by linear_combination (beta + 1) * beta_sq
  have h1a : -2 * (1 + alpha ^ 3) = -4 * alpha ^ (2 : ℤ) := by
    rw [zpow_ofNat, ha3]; linear_combination 4 * alpha_sq
  have h2a : -2 * (1 - alpha ^ 3) = 4 * alpha := by rw [ha3]; ring
  have h1b : -2 * (1 + beta ^ 3) = -4 * beta ^ (2 : ℤ) := by
    rw [zpow_ofNat, hb3]; linear_combination 4 * beta_sq
  have h2b : -2 * (1 - beta ^ 3) = 4 * beta := by rw [hb3]; ring
  have hL_ε : ∀ (ε : ℝ) {k : ℕ},
      (-2 : ℝ) ^ k * ((1 + alpha ^ 3) ^ k + ε * (1 - alpha ^ 3) ^ k +
          ((1 + beta ^ 3) ^ k + ε * (1 - beta ^ 3) ^ k)) =
        (-4 : ℝ) ^ k * ((Int.lucas (2 * k) : ℝ) + ε * ((-1 : ℝ) ^ k * (Int.lucas k : ℝ))) :=
    fun ε {k} ↦ by
    rw [show (-2 : ℝ) ^ k * ((1 + alpha ^ 3) ^ k + ε * (1 - alpha ^ 3) ^ k +
          ((1 + beta ^ 3) ^ k + ε * (1 - beta ^ 3) ^ k)) =
        ((-2 * (1 + alpha ^ 3)) ^ k + (-2 * (1 + beta ^ 3)) ^ k) +
          ε * ((-2 * (1 - alpha ^ 3)) ^ k + (-2 * (1 - beta ^ 3)) ^ k) by
          simp only [mul_pow]; ring,
      h1a, h1b, h2a, h2b, mul_pow, mul_pow, mul_pow, mul_pow,
      show (alpha ^ (2 : ℤ)) ^ k = alpha ^ (2 * (k : ℤ)) by
        rw [← zpow_natCast (alpha ^ (2 : ℤ)), ← zpow_mul],
      show (beta ^ (2 : ℤ)) ^ k = beta ^ (2 * (k : ℤ)) by
        rw [← zpow_natCast (beta ^ (2 : ℤ)), ← zpow_mul],
      show alpha ^ k = alpha ^ (k : ℤ) from (zpow_natCast alpha k).symm,
      show beta ^ k = beta ^ (k : ℤ) from (zpow_natCast beta k).symm,
      ← mul_add, ← mul_add, ← real_lucas_eq (2 * k), ← real_lucas_eq k,
      show (4 : ℝ) ^ k = (-4 : ℝ) ^ k * (-1 : ℝ) ^ k by rw [← mul_pow]; ring]
    ring
  have hF_ε : ∀ (ε : ℝ) {k : ℕ},
      (-2 : ℝ) ^ k * ((1 + alpha ^ 3) ^ k + ε * (1 - alpha ^ 3) ^ k -
          ((1 + beta ^ 3) ^ k + ε * (1 - beta ^ 3) ^ k)) =
        √5 * ((-4 : ℝ) ^ k *
          ((Int.fib (2 * k) : ℝ) + ε * ((-1 : ℝ) ^ k * (Int.fib k : ℝ)))) := fun ε {k} ↦ by
    rw [show (-2 : ℝ) ^ k * ((1 + alpha ^ 3) ^ k + ε * (1 - alpha ^ 3) ^ k -
          ((1 + beta ^ 3) ^ k + ε * (1 - beta ^ 3) ^ k)) =
        ((-2 * (1 + alpha ^ 3)) ^ k - (-2 * (1 + beta ^ 3)) ^ k) +
          ε * ((-2 * (1 - alpha ^ 3)) ^ k - (-2 * (1 - beta ^ 3)) ^ k) by
          simp only [mul_pow]; ring,
      h1a, h1b, h2a, h2b, mul_pow, mul_pow, mul_pow, mul_pow,
      show (alpha ^ (2 : ℤ)) ^ k = alpha ^ (2 * (k : ℤ)) by
        rw [← zpow_natCast (alpha ^ (2 : ℤ)), ← zpow_mul],
      show (beta ^ (2 : ℤ)) ^ k = beta ^ (2 * (k : ℤ)) by
        rw [← zpow_natCast (beta ^ (2 : ℤ)), ← zpow_mul],
      show alpha ^ k = alpha ^ (k : ℤ) from (zpow_natCast alpha k).symm,
      show beta ^ k = beta ^ (k : ℤ) from (zpow_natCast beta k).symm,
      ← mul_sub, ← mul_sub, alpha_zpow_sub_beta_zpow (2 * k), alpha_zpow_sub_beta_zpow k,
      show (4 : ℝ) ^ k = (-4 : ℝ) ^ k * (-1 : ℝ) ^ k by rw [← mul_pow]; ring]
    ring
  have hL3 : (Int.lucas 3 : ℝ) = 4 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, Int.lucas_natCast]; norm_num [Nat.lucas_add_two]
  have h3a : (alpha ^ (3 : ℤ)) = alpha ^ 3 := by simp
  have h3b : (beta ^ (3 : ℤ)) = beta ^ 3 := by simp
  have ht2a := thm2_chebT_add_of_odd (by decide : Odd (3 : ℤ)) n
  have ht2s := thm2_chebT_sub_of_odd (by decide : Odd (3 : ℤ)) n
  rw [h3a, h3b, hL3] at ht2a ht2s
  have h3 := eq_help_ch_id1 hn (√5 / 3)
  have h3a' : -2 * (1 + √5 / 3) = (-4 / 3) * alpha ^ (2 : ℤ) := by
    rw [zpow_ofNat, alpha_sq, alpha_def]; ring
  have h3b' : -2 * (1 - √5 / 3) = (-4 / 3) * beta ^ (2 : ℤ) := by
    rw [zpow_ofNat, beta_sq, beta_def]; ring
  refine ⟨?_, ?_, ht2a, ?_, ?_, ht2s, ?_, ?_⟩
  · have ha := congrArg₂ (· + ·) hA.2 hB.2
    rw [← sum_add_distrib] at ha
    rw [show ((-1 : ℝ) ^ n + 1) * ((T ℝ n).eval (alpha ^ 3) + (T ℝ n).eval (beta ^ 3)) =
        ((-1 : ℝ) ^ n + 1) * (T ℝ n).eval (alpha ^ 3) +
          ((-1 : ℝ) ^ n + 1) * (T ℝ n).eval (beta ^ 3) by ring, ← ha]
    refine sum_congr rfl fun k _ ↦ ?_
    have hk := hL_ε 1 (k := k); simp only [one_mul] at hk
    rw [show (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          ((1 + alpha ^ 3) ^ k + (1 - alpha ^ 3) ^ k) +
        (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          ((1 + beta ^ 3) ^ k + (1 - beta ^ 3) ^ k) =
      ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
        ((-2 : ℝ) ^ k * ((1 + alpha ^ 3) ^ k + (1 - alpha ^ 3) ^ k +
          ((1 + beta ^ 3) ^ k + (1 - beta ^ 3) ^ k))) by ring, hk]; ring
  · have ha := congrArg₂ (· + ·) hA.1 hB.1
    rw [← sum_add_distrib] at ha
    rw [show ((-1 : ℝ) ^ n - 1) * ((T ℝ n).eval (alpha ^ 3) + (T ℝ n).eval (beta ^ 3)) =
        ((-1 : ℝ) ^ n - 1) * (T ℝ n).eval (alpha ^ 3) +
          ((-1 : ℝ) ^ n - 1) * (T ℝ n).eval (beta ^ 3) by ring, ← ha]
    refine sum_congr rfl fun k _ ↦ ?_
    have hk := hL_ε (-1) (k := k)
    rw [show (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          ((1 + alpha ^ 3) ^ k - (1 - alpha ^ 3) ^ k) +
        (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          ((1 + beta ^ 3) ^ k - (1 - beta ^ 3) ^ k) =
      ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
        ((-2 : ℝ) ^ k * ((1 + alpha ^ 3) ^ k + -1 * (1 - alpha ^ 3) ^ k +
          ((1 + beta ^ 3) ^ k + -1 * (1 - beta ^ 3) ^ k))) by ring, hk]; ring
  · have hs := congrArg (· / √5) (congrArg₂ (· - ·) hA.2 hB.2)
    rw [← sum_sub_distrib, div_eq_mul_inv, sum_mul] at hs; simp_rw [← div_eq_mul_inv] at hs
    rw [show (((-1 : ℝ) ^ n + 1) / √5) * ((T ℝ n).eval (alpha ^ 3) - (T ℝ n).eval (beta ^ 3)) =
        (((-1 : ℝ) ^ n + 1) * (T ℝ n).eval (alpha ^ 3) -
          ((-1 : ℝ) ^ n + 1) * (T ℝ n).eval (beta ^ 3)) / √5 by ring, ← hs]
    refine sum_congr rfl fun k _ ↦ ?_
    have hk := hF_ε 1 (k := k); simp only [one_mul] at hk
    rw [show ((-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          ((1 + alpha ^ 3) ^ k + (1 - alpha ^ 3) ^ k) -
        (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          ((1 + beta ^ 3) ^ k + (1 - beta ^ 3) ^ k)) / √5 =
      ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
        ((-2 : ℝ) ^ k * ((1 + alpha ^ 3) ^ k + (1 - alpha ^ 3) ^ k -
          ((1 + beta ^ 3) ^ k + (1 - beta ^ 3) ^ k))) / √5 by ring, hk]
    field_simp [hs5]
  · have hs := congrArg (· / √5) (congrArg₂ (· - ·) hA.1 hB.1)
    rw [← sum_sub_distrib, div_eq_mul_inv, sum_mul] at hs; simp_rw [← div_eq_mul_inv] at hs
    rw [show (((-1 : ℝ) ^ n - 1) / √5) * ((T ℝ n).eval (alpha ^ 3) - (T ℝ n).eval (beta ^ 3)) =
        (((-1 : ℝ) ^ n - 1) * (T ℝ n).eval (alpha ^ 3) -
          ((-1 : ℝ) ^ n - 1) * (T ℝ n).eval (beta ^ 3)) / √5 by ring, ← hs]
    refine sum_congr rfl fun k _ ↦ ?_
    have hk := hF_ε (-1) (k := k)
    rw [show ((-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          ((1 + alpha ^ 3) ^ k - (1 - alpha ^ 3) ^ k) -
        (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          ((1 + beta ^ 3) ^ k - (1 - beta ^ 3) ^ k)) / √5 =
      ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
        ((-2 : ℝ) ^ k * ((1 + alpha ^ 3) ^ k + -1 * (1 - alpha ^ 3) ^ k -
          ((1 + beta ^ 3) ^ k + -1 * (1 - beta ^ 3) ^ k))) / √5 by ring, hk]
    field_simp [hs5]; ring
  · rw [← h3.2]; refine sum_congr rfl fun k _ ↦ ?_
    rw [show (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          ((1 + √5 / 3) ^ k + (1 - √5 / 3) ^ k) =
        ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          ((-2 * (1 + √5 / 3)) ^ k + (-2 * (1 - √5 / 3)) ^ k) by simp only [mul_pow]; ring,
      h3a', h3b', mul_pow, mul_pow,
      show (alpha ^ (2 : ℤ)) ^ k = alpha ^ (2 * (k : ℤ)) by
        rw [← zpow_natCast (alpha ^ (2 : ℤ)), ← zpow_mul],
      show (beta ^ (2 : ℤ)) ^ k = beta ^ (2 * (k : ℤ)) by
        rw [← zpow_natCast (beta ^ (2 : ℤ)), ← zpow_mul],
      ← mul_add, ← real_lucas_eq (2 * k)]; ring
  · have h3f := congrArg (· / √5) h3.1
    rw [div_eq_mul_inv, sum_mul] at h3f; simp_rw [← div_eq_mul_inv] at h3f
    rw [show (((-1 : ℝ) ^ n - 1) / √5) * (T ℝ n).eval (√5 / 3) =
        ((-1 : ℝ) ^ n - 1) * (T ℝ n).eval (√5 / 3) / √5 by ring, ← h3f]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * ((1 + √5 / 3) ^ k - (1 - √5 / 3) ^ k) / √5 =
        ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          ((-2 * (1 + √5 / 3)) ^ k - (-2 * (1 - √5 / 3)) ^ k) / √5 by simp only [mul_pow]; ring,
      h3a', h3b', mul_pow, mul_pow,
      show (alpha ^ (2 : ℤ)) ^ k = alpha ^ (2 * (k : ℤ)) by
        rw [← zpow_natCast (alpha ^ (2 : ℤ)), ← zpow_mul],
      show (beta ^ (2 : ℤ)) ^ k = beta ^ (2 * (k : ℤ)) by
        rw [← zpow_natCast (beta ^ (2 : ℤ)), ← zpow_mul],
      ← mul_sub, alpha_zpow_sub_beta_zpow (2 * k)]; field_simp [hs5]

/-! ### Triple-index, ratio, difference, and `3p / 2p` binomial sums -/

/-- Alternating Girard--Waring sums of `L_{3k + t}` and `F_{3k + t}` for `1 ≤ n` and `t : ℤ`. -/
theorem thm8_triple_index {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    (∑ k ∈ range (n + 1), (-1 : ℝ) ^ ((n : ℤ) - k) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.lucas (3 * k + t) : ℝ) =
      if Even n then (1 / 2 : ℝ) * (Int.lucas t : ℝ) * (Int.lucas n : ℝ)
      else (5 / 2 : ℝ) * (Int.fib t : ℝ) * (Int.fib n : ℝ)) ∧
    (∑ k ∈ range (n + 1), (-1 : ℝ) ^ ((n : ℤ) - k) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.fib (3 * k + t) : ℝ) =
      if Even n then (1 / 2 : ℝ) * (Int.fib t : ℝ) * (Int.lucas n : ℝ)
      else (1 / 2 : ℝ) * (Int.lucas t : ℝ) * (Int.fib n : ℝ)) := by
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  have hs5_2 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1n : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨n, by ring⟩]
  have ha3 : alpha ^ (3 : ℤ) = 2 * alpha + 1 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
    linear_combination (alpha + 1) * alpha_sq
  have hb3 : beta ^ (3 : ℤ) = 2 * beta + 1 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
    linear_combination (beta + 1) * beta_sq
  have ha_lin := congrArg ((-1 : ℝ) ^ n * ·)
    (sum_neg_four_pow_chebT_linear (R := ℝ) hn (alpha ^ (3 : ℤ) / 4))
  have hb_lin := congrArg ((-1 : ℝ) ^ n * ·)
    (sum_neg_four_pow_chebT_linear (R := ℝ) hn (beta ^ (3 : ℤ) / 4))
  rw [← mul_assoc, h1n, one_mul, mul_sum] at ha_lin hb_lin
  have hsumA : ∑ k ∈ range (n + 1), (((-1 : ℝ) ^ n * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ)) * ((-1 : ℝ) * alpha ^ (3 : ℤ)) ^ k) =
      (T ℝ n).eval (√5 / 2) := by
    rw [show 2 * (alpha ^ (3 : ℤ) / 4) - 1 = √5 / 2 by rw [ha3, alpha_def]; ring] at ha_lin
    rw [← ha_lin]; refine sum_congr rfl fun k _ ↦ ?_
    rw [show (-4 : ℝ) ^ k = (-1 : ℝ) ^ k * (4 : ℝ) ^ k by rw [← mul_pow]; ring, div_pow,
      mul_pow]; field_simp
  have hsumB : ∑ k ∈ range (n + 1), (((-1 : ℝ) ^ n * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ)) * ((-1 : ℝ) * beta ^ (3 : ℤ)) ^ k) =
      (-1 : ℝ) ^ n * (T ℝ n).eval (√5 / 2) := by
    rw [show 2 * (beta ^ (3 : ℤ) / 4) - 1 = -(√5 / 2) by rw [hb3, beta_def]; ring,
      T_eval_neg_nat] at hb_lin
    rw [← hb_lin]; refine sum_congr rfl fun k _ ↦ ?_
    rw [show (-4 : ℝ) ^ k = (-1 : ℝ) ^ k * (4 : ℝ) ^ k by rw [← mul_pow]; ring, div_pow,
      mul_pow]; field_simp
  have hT := (lem1_specializations n).2.1
  rw [hT] at hsumA hsumB
  have hb := waring_binet_lucas_fib
    (fun k ↦ (-1 : ℝ) ^ n * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ))
    (-1) 3 t hsumA hsumB
  refine ⟨?_, ?_⟩
  · rw [show ∑ k ∈ range (n + 1), (-1 : ℝ) ^ ((n : ℤ) - k) * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * (Int.lucas (3 * k + t) : ℝ) =
        ∑ k ∈ range (n + 1), (-1 : ℝ) ^ n * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * (-1 : ℝ) ^ k * (Int.lucas (3 * k + t) : ℝ) from
        sum_congr rfl fun k _ ↦ by rw [neg_one_zpow_sub]; ring, hb.1]
    rcases n.even_or_odd with he | ho
    · simp only [he, ↓reduceIte, he.neg_one_pow, one_mul, real_lucas_eq]; ring
    · have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr ho
      simp only [hnot, ↓reduceIte, ho.neg_one_pow]
      rw [show alpha ^ t * (√5 * (Int.fib n : ℝ) / 2) +
            beta ^ t * (-1 * (√5 * (Int.fib n : ℝ) / 2)) =
          (√5 * (Int.fib n : ℝ) / 2) * (alpha ^ t - beta ^ t) by ring,
        alpha_zpow_sub_beta_zpow t]
      linear_combination ((Int.fib n : ℝ) * (Int.fib t : ℝ) / 2) * hs5_2
  · rw [show ∑ k ∈ range (n + 1), (-1 : ℝ) ^ ((n : ℤ) - k) * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * (Int.fib (3 * k + t) : ℝ) =
        ∑ k ∈ range (n + 1), (-1 : ℝ) ^ n * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * (-1 : ℝ) ^ k * (Int.fib (3 * k + t) : ℝ) from
        sum_congr rfl fun k _ ↦ by rw [neg_one_zpow_sub]; ring, hb.2]
    rcases n.even_or_odd with he | ho
    · simp only [he, ↓reduceIte, he.neg_one_pow, one_mul, real_fib_eq]; field_simp [hs5]
    · have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr ho
      simp only [hnot, ↓reduceIte, ho.neg_one_pow, real_lucas_eq]; field_simp [hs5]; ring

/-- Alternating Girard--Waring sum of `(2 L_{2p} / (√5 F_{2p}))^(2k)` for `1 ≤ n` and `p ≠ 0`. -/
theorem thm9_lucas_fib_ratio {n : ℕ} (hn : 1 ≤ n) {p : ℤ} (hp : p ≠ 0) :
    ∑ k ∈ range (n + 1), (-1 : ℝ) ^ ((n : ℤ) - k) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) *
        (2 * (Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ))) ^ (2 * k) =
      (1 / 2 : ℝ) * ((√5 * (Int.fib p : ℝ) / (Int.lucas p : ℝ)) ^ (2 * n) +
        ((Int.lucas p : ℝ) / (√5 * (Int.fib p : ℝ))) ^ (2 * n)) := by
  have hFp : (Int.fib p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hp)
  have hLp : (Int.lucas p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Int.lucas_ne_zero p)
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  have hs5_2 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hF2 : (Int.fib (2 * p) : ℝ) = (Int.fib p : ℝ) * (Int.lucas p : ℝ) := real_fib_two_mul p
  have h1n : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨n, by ring⟩]
  set x := (Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ))
  have h4 := congrArg ((-1 : ℝ) ^ n * ·) (sum_four_pow_chebT (R := ℝ) hn x).2
  rw [← mul_assoc, h1n, one_mul, mul_sum] at h4
  have hwry := eq_wry7jin hp (2 * n)
  push_cast at hwry
  rw [show (√5 * (Int.fib (2 * p) : ℝ)) ^ (2 * n) =
      (5 : ℝ) ^ n * (Int.fib (2 * p) : ℝ) ^ (2 * n) by
    rw [mul_pow, pow_mul (√5 : ℝ) 2 n, hs5_2]] at hwry
  rw [hwry] at h4
  rw [show ∑ k ∈ range (n + 1), (-1 : ℝ) ^ ((n : ℤ) - k) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (2 * (Int.lucas (2 * p) : ℝ) /
          (√5 * (Int.fib (2 * p) : ℝ))) ^ (2 * k) =
      ∑ k ∈ range (n + 1), (-1 : ℝ) ^ n * ((-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * x ^ (2 * k)) from sum_congr rfl fun k _ ↦ by
      simp only [x]
      rw [neg_one_zpow_sub, show (-4 : ℝ) ^ k = (-1 : ℝ) ^ k * (4 : ℝ) ^ k by rw [← mul_pow]; ring,
        show (2 * (Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ))) ^ (2 * k) =
          (4 : ℝ) ^ k * ((Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ))) ^ (2 * k) by
          rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) by rw [pow_mul]; norm_num, ← mul_pow]
          congr 1; ring]
      ring, h4, hF2, mul_pow (Int.fib p : ℝ) (Int.lucas p : ℝ) (2 * n),
    div_pow, div_pow, mul_pow, mul_pow, pow_mul (√5 : ℝ) 2 n, hs5_2]
  field_simp [hFp, hLp]
  rw [← pow_mul (Int.fib p : ℝ) 2 (2 * n), ← pow_mul (Int.lucas p : ℝ) 2 (2 * n),
    ← pow_mul (Int.fib p : ℝ) (2 * n) 2, ← pow_mul (Int.lucas p : ℝ) (2 * n) 2,
    ← pow_mul (5 : ℝ) n 2]; ring_nf

private lemma fib_add_mul_fib_sub (p q : ℤ) :
    (Int.fib (p + q) : ℝ) * (Int.fib (p - q) : ℝ) =
      (Int.fib p : ℝ) ^ 2 - (-1 : ℝ) ^ (p - q) * (Int.fib q : ℝ) ^ 2 := by
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  rw [real_fib_eq (p + q), real_fib_eq (p - q), real_fib_eq p, real_fib_eq q]
  have hab : ∀ m : ℤ, alpha ^ m * beta ^ m = (-1 : ℝ) ^ m := fun m ↦ by
    rw [← mul_zpow, alpha_mul_beta]
  have h1 : alpha ^ (p + q) * alpha ^ (p - q) = alpha ^ p * alpha ^ p := by
    rw [← zpow_add₀ alpha_ne_zero, ← zpow_add₀ alpha_ne_zero]; congr 1; ring
  have h2 : beta ^ (p + q) * beta ^ (p - q) = beta ^ p * beta ^ p := by
    rw [← zpow_add₀ beta_ne_zero, ← zpow_add₀ beta_ne_zero]; congr 1; ring
  have h3 : alpha ^ (p + q) * beta ^ (p - q) = (-1 : ℝ) ^ (p - q) * (alpha ^ q * alpha ^ q) := by
    rw [show p + q = (p - q) + 2 * q by ring, zpow_add₀ alpha_ne_zero, mul_assoc,
      mul_comm (alpha ^ (2 * q)), ← mul_assoc, hab (p - q), two_mul, zpow_add₀ alpha_ne_zero]
  have h4 : beta ^ (p + q) * alpha ^ (p - q) = (-1 : ℝ) ^ (p - q) * (beta ^ q * beta ^ q) := by
    rw [show p + q = (p - q) + 2 * q by ring, zpow_add₀ beta_ne_zero, mul_assoc,
      mul_comm (beta ^ (2 * q)), ← mul_assoc, mul_comm (beta ^ (p - q)), hab (p - q),
      two_mul, zpow_add₀ beta_ne_zero]
  have h5 : (-1 : ℝ) ^ (p - q) * (alpha ^ q * beta ^ q) = alpha ^ p * beta ^ p := by
    rw [hab q, hab p, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; congr 1; ring
  field_simp [hs5]; linear_combination h1 + h2 - h3 - h4 - 2 * h5

private lemma neg_one_zpow_sq (m : ℤ) : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
    show (-1 : ℝ) ^ ((2 : ℕ) : ℤ) = 1 by rw [zpow_natCast]; norm_num, one_zpow]

private lemma inv_pow_eq_of_sq_eq_one {a : ℝ} (ha : a ^ 2 = 1) (k : ℕ) : (a ^ k)⁻¹ = a ^ k :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_add, ← two_mul, pow_mul, ha, one_pow])

/-- Alternating Girard--Waring sum of `(F_{p+q} F_{p-q} / (F_p F_q))^(2k)` for `1 ≤ n` and
nonzero `p, q : ℤ`. -/
theorem thm10_fib_diff {n : ℕ} (hn : 1 ≤ n) {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∑ k ∈ range (n + 1), (-1 : ℝ) ^ ((p - q) * ((n : ℤ) - k)) *
        ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
        ((Int.fib (p + q) : ℝ) * (Int.fib (p - q) : ℝ) /
          ((Int.fib p : ℝ) * (Int.fib q : ℝ))) ^ (2 * k) =
      ((Int.fib p : ℝ) ^ (4 * n) + (Int.fib q : ℝ) ^ (4 * n)) /
        (2 * (Int.fib q : ℝ) ^ (2 * n) * (Int.fib p : ℝ) ^ (2 * n)) := by
  have hFp : (Int.fib p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hp)
  have hFq : (Int.fib q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hq)
  set e := (-1 : ℝ) ^ (p - q)
  have he_ne : e ≠ 0 := zpow_ne_zero _ (by norm_num)
  have he2 : e ^ 2 = 1 := neg_one_zpow_sq (p - q)
  have he3 : e ^ 3 = e := by linear_combination e * he2
  have he4 : e ^ 4 = 1 := by linear_combination (e ^ 2 + 1) * he2
  set z := -e * ((Int.fib (p + q) : ℝ) * (Int.fib (p - q) : ℝ) /
    (2 * (Int.fib p : ℝ) * (Int.fib q : ℝ))) ^ 2
  set w := -e * ((Int.fib p : ℝ) / (Int.fib q : ℝ)) ^ 2
  have hw_ne : w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr he_ne) (pow_ne_zero 2 (div_ne_zero hFp hFq))
  have h2z : 2 * z - 1 = (w + w⁻¹) / 2 := by
    have hff := fib_add_mul_fib_sub p q
    change (Int.fib (p + q) : ℝ) * (Int.fib (p - q) : ℝ) =
      (Int.fib p : ℝ) ^ 2 - e * (Int.fib q : ℝ) ^ 2 at hff
    simp only [z, w]; rw [hff, div_pow, div_pow, mul_inv, inv_div]
    field_simp [hFp, hFq, he_ne]; ring_nf; rw [he4, he3, he2]; ring
  have hlin := sum_neg_four_pow_chebT_linear (R := ℝ) hn z
  rw [h2z, chebT_eval_half_add_inv hw_ne n] at hlin
  have h1n : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨n, by ring⟩]
  have hwn : (-1 : ℝ) ^ n * ((w ^ n + w⁻¹ ^ n) / 2) =
      e ^ (n : ℤ) * (((Int.fib p : ℝ) ^ (4 * n) + (Int.fib q : ℝ) ^ (4 * n)) /
        (2 * (Int.fib q : ℝ) ^ (2 * n) * (Int.fib p : ℝ) ^ (2 * n))) := by
    simp only [w, mul_pow, inv_pow, div_pow, neg_pow e n, mul_inv, inv_pow_eq_of_sq_eq_one he2 n,
      inv_pow_eq_of_sq_eq_one (neg_one_sq : (-1 : ℝ) ^ 2 = 1) n, zpow_natCast]
    field_simp [hFp, hFq]
    rw [sq ((-1 : ℝ) ^ n), h1n, one_mul, ← pow_mul (Int.fib p : ℝ) 2 n,
      ← pow_mul (Int.fib p : ℝ) (2 * n) 2, ← pow_mul (Int.fib q : ℝ) 2 n,
      ← pow_mul (Int.fib q : ℝ) (2 * n) 2, show 2 * n * 2 = 4 * n by ring]; ring
  rw [hwn] at hlin
  have hm := congrArg (e ^ (n : ℤ) * ·) hlin
  have hen2 : e ^ (n : ℤ) * e ^ (n : ℤ) = 1 := by
    rw [zpow_natCast, ← pow_add, ← two_mul, pow_mul, he2, one_pow]
  rw [← mul_assoc, hen2, one_mul, mul_sum] at hm
  rw [← hm]; refine sum_congr rfl fun k _ ↦ ?_
  have hzpow : (-1 : ℝ) ^ ((p - q) * ((n : ℤ) - k)) = e ^ (n : ℤ) * (-e) ^ k * (-1 : ℝ) ^ k := by
    have hek : (e ^ (k : ℤ))⁻¹ = e ^ k := by
      rw [zpow_natCast]; exact inv_pow_eq_of_sq_eq_one he2 k
    have h1k : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨k, by ring⟩]
    rw [zpow_mul, show (-1 : ℝ) ^ (p - q) = e from rfl, sub_eq_add_neg, zpow_add₀ he_ne,
      zpow_neg, hek, neg_pow e k]
    linear_combination -(e ^ (n : ℤ) * e ^ k) * h1k
  rw [hzpow]; simp only [z, div_pow, mul_pow, ← pow_mul]
  rw [show (-4 : ℝ) ^ k = (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k) by
    rw [pow_mul, ← mul_pow]; norm_num]
  field_simp [hFp, hFq]

private lemma fib_three_mul (p : ℤ) :
    (Int.fib (3 * p) : ℝ) = (Int.fib p : ℝ) * ((Int.lucas p : ℝ) ^ 2 - (-1 : ℝ) ^ p) := by
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  rw [real_fib_eq (3 * p), real_fib_eq p, real_lucas_eq p]
  have hab : alpha ^ p * beta ^ p = (-1 : ℝ) ^ p := by rw [← mul_zpow, alpha_mul_beta]
  have ha3 : alpha ^ (3 * p) = alpha ^ p * alpha ^ p * alpha ^ p := by
    rw [show 3 * p = p + p + p by ring, zpow_add₀ alpha_ne_zero, zpow_add₀ alpha_ne_zero]
  have hb3 : beta ^ (3 * p) = beta ^ p * beta ^ p * beta ^ p := by
    rw [show 3 * p = p + p + p by ring, zpow_add₀ beta_ne_zero, zpow_add₀ beta_ne_zero]
  rw [ha3, hb3]; field_simp [hs5]
  linear_combination (-(alpha ^ p - beta ^ p)) * hab

private lemma lucas_three_mul (p : ℤ) :
    (Int.lucas (3 * p) : ℝ) = (Int.lucas p : ℝ) * (5 * (Int.fib p : ℝ) ^ 2 + (-1 : ℝ) ^ p) := by
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  have hs5_2 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [real_lucas_eq (3 * p), real_lucas_eq p, real_fib_eq p]
  have hab : alpha ^ p * beta ^ p = (-1 : ℝ) ^ p := by rw [← mul_zpow, alpha_mul_beta]
  have ha3 : alpha ^ (3 * p) = alpha ^ p * alpha ^ p * alpha ^ p := by
    rw [show 3 * p = p + p + p by ring, zpow_add₀ alpha_ne_zero, zpow_add₀ alpha_ne_zero]
  have hb3 : beta ^ (3 * p) = beta ^ p * beta ^ p * beta ^ p := by
    rw [show 3 * p = p + p + p by ring, zpow_add₀ beta_ne_zero, zpow_add₀ beta_ne_zero]
  rw [ha3, hb3]; field_simp [hs5]; rw [hs5_2]
  linear_combination 5 * (alpha ^ p + beta ^ p) * hab

/-- Alternating Girard--Waring sums of `(F_{3p} / F_{2p})^(2k)` and
`5^(n-k) (L_{3p} / F_{2p})^(2k)` for `1 ≤ n` and `p ≠ 0`. -/
theorem thm11_triple_double {n : ℕ} (hn : 1 ≤ n) {p : ℤ} (hp : p ≠ 0) :
    (∑ k ∈ range (n + 1), (-1 : ℝ) ^ (p * ((n : ℤ) - k)) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * ((Int.fib (3 * p) : ℝ) / (Int.fib (2 * p) : ℝ)) ^ (2 * k) =
      ((Int.lucas p : ℝ) ^ (4 * n) + 1) / (2 * (Int.lucas p : ℝ) ^ (2 * n))) ∧
    (∑ k ∈ range (n + 1), (-1 : ℝ) ^ ((p + 1) * ((n : ℤ) - k)) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (5 : ℝ) ^ (n - k) *
        ((Int.lucas (3 * p) : ℝ) / (Int.fib (2 * p) : ℝ)) ^ (2 * k) =
      ((5 : ℝ) ^ (2 * n) * (Int.fib p : ℝ) ^ (4 * n) + 1) / (2 * (Int.fib p : ℝ) ^ (2 * n))) := by
  have hFp : (Int.fib p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hp)
  have hLp : (Int.lucas p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Int.lucas_ne_zero p)
  have hF2p : (Int.fib (2 * p) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp (by omega))
  have hF2 : (Int.fib (2 * p) : ℝ) = (Int.fib p : ℝ) * (Int.lucas p : ℝ) := real_fib_two_mul p
  set s := (-1 : ℝ) ^ p
  have hs2 : s ^ 2 = 1 := neg_one_zpow_sq p
  have hs3 : s ^ 3 = s := by linear_combination s * hs2
  have hs4 : s ^ 4 = 1 := by linear_combination (s ^ 2 + 1) * hs2
  have hs_ne : s ≠ 0 := zpow_ne_zero p (by norm_num)
  have hsn2 : s ^ (n : ℤ) * s ^ (n : ℤ) = 1 := by
    rw [zpow_natCast, ← pow_add, ← two_mul, pow_mul, hs2, one_pow]
  have h1n : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨n, by ring⟩]
  refine ⟨?_, ?_⟩
  · set z₁ := -s * ((Int.fib (3 * p) : ℝ) / (2 * (Int.fib (2 * p) : ℝ))) ^ 2
    set w₁ := -s * (Int.lucas p : ℝ) ^ 2
    have hw1 : w₁ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hs_ne) (pow_ne_zero 2 hLp)
    have h2z1 : 2 * z₁ - 1 = (w₁ + w₁⁻¹) / 2 := by
      simp only [z₁, w₁]; rw [fib_three_mul p, hF2]
      change 2 * (-s * ((Int.fib p : ℝ) * ((Int.lucas p : ℝ) ^ 2 - s) /
        (2 * ((Int.fib p : ℝ) * (Int.lucas p : ℝ)))) ^ 2) - 1 =
        (-s * (Int.lucas p : ℝ) ^ 2 + (-s * (Int.lucas p : ℝ) ^ 2)⁻¹) / 2
      field_simp [hFp, hLp, hs_ne]; ring_nf; rw [hs4, hs3, hs2]; ring
    have hlin := sum_neg_four_pow_chebT_linear (R := ℝ) hn z₁
    rw [h2z1, chebT_eval_half_add_inv hw1 n] at hlin
    have hm := congrArg (s ^ (n : ℤ) * ·) hlin
    have hR : s ^ (n : ℤ) * ((-1 : ℝ) ^ n * ((w₁ ^ n + w₁⁻¹ ^ n) / 2)) =
        ((Int.lucas p : ℝ) ^ (4 * n) + 1) / (2 * (Int.lucas p : ℝ) ^ (2 * n)) := by
      simp only [w₁, mul_pow, inv_pow, neg_pow s n, zpow_natCast]
      field_simp [hLp]
      rw [sq ((-1 : ℝ) ^ n), h1n, mul_one, ← pow_mul s n 2, mul_comm n 2, pow_mul,
        hs2, one_pow, one_mul, ← pow_mul (Int.lucas p : ℝ) 2 n,
        ← pow_mul (Int.lucas p : ℝ) (2 * n) 2, show 2 * n * 2 = 4 * n by ring]; ring
    rw [hR, mul_sum] at hm; rw [← hm]; refine sum_congr rfl fun k _ ↦ ?_
    have hzpow : (-1 : ℝ) ^ (p * ((n : ℤ) - k)) = s ^ (n : ℤ) * (-s) ^ k * (-1 : ℝ) ^ k := by
      have hsk : (s ^ (k : ℤ))⁻¹ = s ^ k := by
        rw [zpow_natCast]; exact inv_pow_eq_of_sq_eq_one hs2 k
      have h1k : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨k, by ring⟩]
      rw [zpow_mul, show (-1 : ℝ) ^ p = s from rfl, sub_eq_add_neg, zpow_add₀ hs_ne, zpow_neg,
        hsk, neg_pow s k]
      linear_combination -(s ^ (n : ℤ) * s ^ k) * h1k
    rw [hzpow]; simp only [z₁, div_pow, mul_pow, ← pow_mul]
    rw [show (-4 : ℝ) ^ k = (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k) by
      rw [pow_mul, ← mul_pow]; norm_num]
    field_simp [hF2p]
  · set z₂ := s * ((Int.lucas (3 * p) : ℝ) / (2 * √5 * (Int.fib (2 * p) : ℝ))) ^ 2
    set w₂ := s * (5 * (Int.fib p : ℝ) ^ 2)
    have hs5 : (√5 : ℝ) ≠ 0 := by positivity
    have hs5_2 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hw2 : w₂ ≠ 0 := mul_ne_zero hs_ne (mul_ne_zero (by norm_num) (pow_ne_zero 2 hFp))
    have h2z2 : 2 * z₂ - 1 = (w₂ + w₂⁻¹) / 2 := by
      simp only [z₂, w₂]; rw [lucas_three_mul p, hF2]
      change 2 * (s * ((Int.lucas p : ℝ) * (5 * (Int.fib p : ℝ) ^ 2 + s) /
        (2 * √5 * ((Int.fib p : ℝ) * (Int.lucas p : ℝ)))) ^ 2) - 1 =
        (s * (5 * (Int.fib p : ℝ) ^ 2) + (s * (5 * (Int.fib p : ℝ) ^ 2))⁻¹) / 2
      simp only [div_pow, mul_pow, hs5_2]; field_simp [hFp, hLp, hs_ne]
      ring_nf; rw [hs4, hs3, hs2]; ring
    have hlin := sum_neg_four_pow_chebT_linear (R := ℝ) hn z₂
    rw [h2z2, chebT_eval_half_add_inv hw2 n] at hlin
    have hm := congrArg (((-1 : ℝ) ^ n * s ^ (n : ℤ) * (5 : ℝ) ^ n) * ·) hlin
    have hR : ((-1 : ℝ) ^ n * s ^ (n : ℤ) * (5 : ℝ) ^ n) *
          ((-1 : ℝ) ^ n * ((w₂ ^ n + w₂⁻¹ ^ n) / 2)) =
        ((5 : ℝ) ^ (2 * n) * (Int.fib p : ℝ) ^ (4 * n) + 1) / (2 * (Int.fib p : ℝ) ^ (2 * n)) := by
      simp only [w₂, mul_pow, inv_pow, zpow_natCast]
      field_simp [hFp]
      rw [sq ((-1 : ℝ) ^ n), h1n, one_mul, ← pow_mul s n 2, mul_comm n 2, pow_mul,
        hs2, one_pow, one_mul, ← pow_mul (5 : ℝ) n 2, show n * 2 = 2 * n by ring,
        ← pow_mul (Int.fib p : ℝ) 2 n, ← pow_mul (Int.fib p : ℝ) (2 * n) 2,
        show 2 * n * 2 = 4 * n by ring]; ring
    rw [hR, mul_sum] at hm; rw [← hm]; refine sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hzpow : (-1 : ℝ) ^ ((p + 1) * ((n : ℤ) - k)) =
        (-1 : ℝ) ^ n * s ^ (n : ℤ) * s ^ k * (-1 : ℝ) ^ k := by
      have hsk : (s ^ (k : ℤ))⁻¹ = s ^ k := by
        rw [zpow_natCast]; exact inv_pow_eq_of_sq_eq_one hs2 k
      rw [zpow_mul, show (-1 : ℝ) ^ (p + 1) = (-1 : ℝ) * s by
          rw [zpow_add₀ (by norm_num), zpow_one, mul_comm],
        mul_zpow, neg_one_zpow_sub, sub_eq_add_neg, zpow_add₀ hs_ne, zpow_neg, hsk]; ring
    have hp5 : (5 : ℝ) ^ n = (5 : ℝ) ^ (n - k) * (5 : ℝ) ^ k := by
      rw [← pow_add, show (n - k) + k = n by omega]
    rw [hzpow, hp5]; simp only [z₂, div_pow, mul_pow, hs5_2, ← pow_mul]
    rw [show (-4 : ℝ) ^ k = (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k) by
      rw [pow_mul, ← mul_pow]; norm_num]
    field_simp [hF2p]

end Papers.arxiv_2308_04567
