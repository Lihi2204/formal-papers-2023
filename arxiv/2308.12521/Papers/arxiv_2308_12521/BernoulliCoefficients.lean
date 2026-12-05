module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yayun Wu, "The generalized Bernoulli
   numbers and its relation with the Riemann zeta function at odd-integer arguments",
   arXiv:2308.12521, https://arxiv.org/abs/2308.12521. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.NumberTheory.BernoulliPolynomial.HigherOrderBernoulli
public import Mathlib.Basic.Complex.Basic

/-!
# Generalized Bernoulli Numbers and Residue Coefficients

This module develops the generalized Bernoulli number and residue polynomial machinery for the
partial-fraction evaluation of odd Riemann zeta values:

- the Srivastava--Todorov explicit formula for higher-order Bernoulli numbers $B_n^{(l)}$;
- the coefficients $b_j^{(l)} = \frac{(-1)^{l - j}}{(l - j)!} B_{l - j}^{(l)}$, their Stirling
  first-kind identity $(l - 1)!\, b_j^{(l)} = (j - 1)!\, \genfrac{[}{]}{0pt}{}{l}{j}$,
  boundary values $b_l^{(l)} = b_1^{(l)} = 1$, residue polynomial evaluations $D_l(z)$, and
  closed values for $1 \le l \le 7$.

## Source correspondence

Formalizes the higher-order Bernoulli and residue coefficient formulas of
`Generalized_Bernoulli_numbers_and__Riemann_zeta_function.tex`
(`arXiv:2308.12521`):

- Section 3.1--3.2 (`bCoeff`, `dEval`):
  `factorial_mul_bCoeff_eq_factorial_mul_stirlingFirst`, `bCoeff_self`, `bCoeff_one_right`,
  `bCoeff_eq_factorial_mul_stirlingFirst_div`, `dEval_def`;
- Section 4 (`higherOrderBernoulli_eq_srivastavaTodorov`, explicit `bCoeff_three_two` through
  `bCoeff_seven_six` and `dEval_one` through `dEval_seven`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_12521

open Finset

/-! ### 1. The Srivastava–Todorov formula for higher-order Bernoulli numbers -/

section SrivastavaTodorov

private noncomputable def expDivX : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ 1 / ((k + 1).factorial : ℚ)

private lemma X_mul_expDivX : PowerSeries.X * expDivX = PowerSeries.exp ℚ - 1 := by
  ext n
  cases n with
  | zero => simp [expDivX]
  | succ n =>
    simp [expDivX, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_exp]

private lemma bernoulliPowerSeries_mul_expDivX :
    bernoulliPowerSeries ℚ * expDivX = 1 := by
  rw [← PowerSeries.X_mul_inj]
  calc
    PowerSeries.X * (bernoulliPowerSeries ℚ * expDivX)
        = bernoulliPowerSeries ℚ * (PowerSeries.X * expDivX) := by ring
    _ = bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1) := by rw [X_mul_expDivX]
    _ = PowerSeries.X * 1 := by rw [bernoulliPowerSeries_mul_exp_sub_one, mul_one]

private lemma coeff_pow_eq_zero_of_constantCoeff_zero {U : PowerSeries ℚ}
    (hU : PowerSeries.constantCoeff U = 0) {j k : ℕ} (hjk : j < k) :
    PowerSeries.coeff j (U ^ k) = 0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
    rcases eq_or_ne p.1 0 with hp0 | hp0
    · rw [hp0, PowerSeries.coeff_zero_eq_constantCoeff, hU, zero_mul]
    · rw [ih (by omega), mul_zero]

private lemma choose_mul_choose_eq_mul_sub {l₀ k r : ℕ} (hrk : r ≤ k) :
    (l₀ + k).choose k * k.choose r = (l₀ + r).choose r * (l₀ + k).choose (k - r) := by
  have hpos : 0 < r.factorial * (k - r).factorial * l₀.factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (k - r)))
      (Nat.factorial_pos l₀)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 : k.choose r * r.factorial * (k - r).factorial = k.factorial :=
    Nat.choose_mul_factorial_mul_factorial hrk
  have h2 : (l₀ + k).choose k * k.factorial * l₀.factorial = (l₀ + k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k l₀)
    rwa [Nat.add_sub_cancel] at h
  have h3 : (l₀ + r).choose r * r.factorial * l₀.factorial = (l₀ + r).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r l₀)
    rwa [Nat.add_sub_cancel] at h
  have h4 : (l₀ + k).choose (k - r) * (k - r).factorial * (l₀ + r).factorial =
      (l₀ + k).factorial := by
    have hkr : k - r ≤ l₀ + k := by omega
    have h := Nat.choose_mul_factorial_mul_factorial hkr
    rwa [show l₀ + k - (k - r) = l₀ + r by omega] at h
  calc
    (l₀ + k).choose k * k.choose r * (r.factorial * (k - r).factorial * l₀.factorial)
        = (l₀ + k).choose k * (k.choose r * r.factorial * (k - r).factorial) * l₀.factorial := by
          ring
    _ = (l₀ + k).choose k * k.factorial * l₀.factorial := by rw [h1]
    _ = (l₀ + k).factorial := h2
    _ = (l₀ + k).choose (k - r) * (k - r).factorial * (l₀ + r).factorial := h4.symm
    _ = (l₀ + k).choose (k - r) * (k - r).factorial *
          ((l₀ + r).choose r * r.factorial * l₀.factorial) := by rw [h3]
    _ = (l₀ + r).choose r * (l₀ + k).choose (k - r) *
          (r.factorial * (k - r).factorial * l₀.factorial) := by ring

private lemma sum_choose_neg_mul_choose_eq_one (l₀ n r : ℕ) (hrn : r ≤ n) :
    ∑ m ∈ Finset.range (n - r + 1),
      ((-1 : ℤ) ^ m * (((l₀ + 1 + n).choose (n - r - m) : ℤ) *
        ((l₀ + r + m).choose m : ℤ))) = 1 := by
  have hcv := Ring.add_choose_eq (r := ((l₀ + 1 + n : ℕ) : ℤ))
    (s := -((l₀ + r + 1 : ℕ) : ℤ)) (n - r) (Commute.all _ _)
  have hsum : ((l₀ + 1 + n : ℕ) : ℤ) + (-((l₀ + r + 1 : ℕ) : ℤ)) = ((n - r : ℕ) : ℤ) := by
    omega
  rw [hsum, Ring.choose_natCast, Nat.choose_self, Nat.cast_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcv
  dsimp only at hcv
  rw [← Finset.sum_range_reflect]
  refine (Finset.sum_congr rfl fun m hm ↦ ?_).trans hcv.symm
  have hm_le : m ≤ n - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hr_sub : n - r + 1 - 1 - m = n - r - m := by omega
  rw [hr_sub, Ring.choose_natCast, Ring.choose_neg]
  have hch : (((l₀ + r + 1 : ℕ) : ℤ) + ((n - r - m : ℕ) : ℤ) - 1) =
      ((l₀ + r + (n - r - m) : ℕ) : ℤ) := by omega
  rw [hch, Ring.choose_natCast, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast,
    show n - r - (n - r - m) = m by omega]
  ring

private lemma srivastava_poly_eq (l₀ n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      Polynomial.C (((l₀ + 1 + n).choose (n - k) : ℚ) * ((l₀ + k).choose k : ℚ) *
        (-1 : ℚ) ^ k) * (1 + Polynomial.X) ^ k) =
      ∑ r ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : ℚ) ^ r * ((l₀ + r).choose r : ℚ)) * Polynomial.X ^ r := by
  ext r
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hrn : r ≤ n
  · have hite : ∀ x ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ x * ((l₀ + x).choose x : ℚ) * (if r = x then 1 else 0) =
          if x = r then (-1 : ℚ) ^ x * ((l₀ + x).choose x : ℚ) else 0 := fun x _ ↦ by
      by_cases h : x = r
      · subst h; simp
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' (Finset.range (n + 1)) r,
      ite_eq_left (Finset.mem_range.mpr (by omega))]
    have hcoeff_pow : ∀ k : ℕ, ((1 + Polynomial.X : Polynomial ℚ) ^ k).coeff r =
        (k.choose r : ℚ) := fun k ↦ by
      rw [add_comm (1 : Polynomial ℚ) Polynomial.X, Polynomial.coeff_X_add_one_pow]
    simp_rw [hcoeff_pow]
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
          ((l₀ + 1 + n).choose (n - k) : ℚ) * ((l₀ + k).choose k : ℚ) *
            (-1 : ℚ) ^ k * (k.choose r : ℚ) =
          ∑ k ∈ Finset.Ico r (n + 1),
            ((l₀ + 1 + n).choose (n - k) : ℚ) * ((l₀ + k).choose k : ℚ) *
              (-1 : ℚ) ^ k * (k.choose r : ℚ) := by
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le r) (by omega)]
      have hzero :
          ∑ k ∈ Finset.Ico 0 r,
            ((l₀ + 1 + n).choose (n - k) : ℚ) * ((l₀ + k).choose k : ℚ) *
              (-1 : ℚ) ^ k * (k.choose r : ℚ) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        simp [Nat.choose_eq_zero_of_lt (Finset.mem_Ico.mp hk).2]
      rw [hzero, zero_add]
    rw [hsplit]
    have hshift :
        ∑ k ∈ Finset.Ico r (n + 1),
          ((l₀ + 1 + n).choose (n - k) : ℚ) * ((l₀ + k).choose k : ℚ) *
            (-1 : ℚ) ^ k * (k.choose r : ℚ) =
          ∑ m ∈ Finset.range (n - r + 1),
            ((-1 : ℚ) ^ r * ((l₀ + r).choose r : ℚ)) *
              ((-1 : ℚ) ^ m * (((l₀ + 1 + n).choose (n - r - m) : ℚ) *
                ((l₀ + r + m).choose m : ℚ))) := by
      refine Finset.sum_bij (fun k _ ↦ k - r) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro m hm; rw [Finset.mem_range] at hm
        exact ⟨r + m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have hkr : r ≤ k := (Finset.mem_Ico.mp hk).1
        have hch : ((l₀ + k).choose k : ℚ) * (k.choose r : ℚ) =
            ((l₀ + r).choose r : ℚ) * ((l₀ + k).choose (k - r) : ℚ) := by
          exact_mod_cast choose_mul_choose_eq_mul_sub hkr
        have hpow : (-1 : ℚ) ^ k = (-1 : ℚ) ^ r * (-1 : ℚ) ^ (k - r) := by
          rw [← pow_add, Nat.add_sub_cancel' hkr]
        have hsub1 : n - k = n - r - (k - r) := by omega
        have hadd1 : l₀ + k = l₀ + r + (k - r) := by omega
        calc
          ((l₀ + 1 + n).choose (n - k) : ℚ) * ((l₀ + k).choose k : ℚ) *
              (-1 : ℚ) ^ k * (k.choose r : ℚ)
              = ((l₀ + 1 + n).choose (n - k) : ℚ) * (-1 : ℚ) ^ k *
                  (((l₀ + k).choose k : ℚ) * (k.choose r : ℚ)) := by ring
          _ = ((l₀ + 1 + n).choose (n - r - (k - r)) : ℚ) *
                ((-1 : ℚ) ^ r * (-1 : ℚ) ^ (k - r)) *
                (((l₀ + r).choose r : ℚ) * ((l₀ + r + (k - r)).choose (k - r) : ℚ)) := by
              rw [hch, hpow, hsub1, hadd1]
          _ = (-1 : ℚ) ^ r * ((l₀ + r).choose r : ℚ) *
                ((-1 : ℚ) ^ (k - r) *
                  (((l₀ + 1 + n).choose (n - r - (k - r)) : ℚ) *
                    ((l₀ + r + (k - r)).choose (k - r) : ℚ))) := by ring
    rw [hshift, ← Finset.mul_sum]
    have hcvq :
        ∑ m ∈ Finset.range (n - r + 1),
          (-1 : ℚ) ^ m * (((l₀ + 1 + n).choose (n - r - m) : ℚ) *
            ((l₀ + r + m).choose m : ℚ)) = 1 := by
      exact_mod_cast sum_choose_neg_mul_choose_eq_one l₀ n r hrn
    rw [hcvq, mul_one]
  · have hrhs0 :
        ∑ x ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ x * ((l₀ + x).choose x : ℚ) * (if r = x then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxn : x ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      rw [ite_eq_right (by omega), mul_zero]
    rw [hrhs0]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkr : k < r := by rw [Finset.mem_range] at hk; omega
    have hcoeff0 : ((1 + Polynomial.X : Polynomial ℚ) ^ k).coeff r = 0 := by
      rw [add_comm (1 : Polynomial ℚ) Polynomial.X, Polynomial.coeff_X_add_one_pow,
        Nat.choose_eq_zero_of_lt hkr, Nat.cast_zero]
    rw [hcoeff0, mul_zero]

private lemma srivastava_trunc_mul (l₀ n : ℕ) :
    ∃ Q : Polynomial ℚ,
      (∑ r ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : ℚ) ^ r * ((l₀ + r).choose r : ℚ)) * Polynomial.X ^ r) *
          (1 + Polynomial.X) ^ (l₀ + 1) - 1 =
        Polynomial.X ^ (n + 1) * Q := by
  let T : Polynomial ℚ :=
    ∑ r ∈ Finset.range (n + 1),
      Polynomial.C ((-1 : ℚ) ^ r * ((l₀ + r).choose r : ℚ)) * Polynomial.X ^ r
  let P : Polynomial ℚ := T * (1 + Polynomial.X) ^ (l₀ + 1) - 1
  have hzero : ∀ m ≤ n, P.coeff m = 0 := by
    intro m hm
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_one,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only
    have hsum :
        ∑ k ∈ Finset.range (m + 1),
          T.coeff k * ((1 + Polynomial.X : Polynomial ℚ) ^ (l₀ + 1)).coeff (m - k) =
            if 0 = m then 1 else 0 := by
      have hcv := Ring.add_choose_eq (r := -((l₀ + 1 : ℕ) : ℤ)) (s := ((l₀ + 1 : ℕ) : ℤ))
        m (Commute.all _ _)
      rw [neg_add_cancel, Ring.choose_zero_ite, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        at hcv
      dsimp only at hcv
      have hcvq :
          ∑ k ∈ Finset.range (m + 1),
            ((-1 : ℚ) ^ k * ((l₀ + k).choose k : ℚ)) * ((l₀ + 1).choose (m - k) : ℚ) =
              if 0 = m then 1 else 0 := by
        have hcv' :
            ∑ k ∈ Finset.range (m + 1),
              (((-1 : ℤ) ^ k * ((l₀ + k).choose k : ℤ)) * ((l₀ + 1).choose (m - k) : ℤ)) =
                if m = 0 then (1 : ℤ) else 0 := by
          refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hcv.symm
          rw [Ring.choose_neg, Ring.choose_natCast]
          have hch : (((l₀ + 1 : ℕ) : ℤ) + (k : ℤ) - 1) = ((l₀ + k : ℕ) : ℤ) := by omega
          rw [hch, Ring.choose_natCast, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]
        have hcast :
            ∑ k ∈ Finset.range (m + 1),
              ((-1 : ℚ) ^ k * ((l₀ + k).choose k : ℚ)) * ((l₀ + 1).choose (m - k) : ℚ) =
                if m = 0 then 1 else 0 := by exact_mod_cast hcv'
        simpa only [eq_comm] using hcast
      rw [← hcvq]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := by rw [Finset.mem_range] at hk; omega
      have hT : T.coeff k = (-1 : ℚ) ^ k * ((l₀ + k).choose k : ℚ) := by
        simp only [T, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hite : ∀ x ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ x * ((l₀ + x).choose x : ℚ) * (if k = x then 1 else 0) =
              if x = k then (-1 : ℚ) ^ x * ((l₀ + x).choose x : ℚ) else 0 := fun x _ ↦ by
          by_cases h : x = k
          · subst h; simp
          · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
        rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' (Finset.range (n + 1)) k,
          ite_eq_left (Finset.mem_range.mpr (by omega))]
      have hpow : ((1 + Polynomial.X : Polynomial ℚ) ^ (l₀ + 1)).coeff (m - k) =
          ((l₀ + 1).choose (m - k) : ℚ) := by
        rw [add_comm (1 : Polynomial ℚ) Polynomial.X, Polynomial.coeff_X_add_one_pow]
      rw [hT, hpow]
    rw [hsum, show (if 0 = m then (1 : ℚ) else 0) = if m = 0 then 1 else 0 by
      simp only [eq_comm], sub_self]
  refine ⟨∑ m ∈ Finset.Ico (n + 1) (P.natDegree + 1),
    Polynomial.C (P.coeff m) * Polynomial.X ^ (m - (n + 1)), ?_⟩
  change P = Polynomial.X ^ (n + 1) * ∑ m ∈ Finset.Ico (n + 1) (P.natDegree + 1),
    Polynomial.C (P.coeff m) * Polynomial.X ^ (m - (n + 1))
  rw [Finset.mul_sum]
  have hP : P = ∑ m ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (P.coeff m) * Polynomial.X ^ m := by
    have hs := P.as_sum_range' (n := P.natDegree + 1) (Nat.lt_succ_self _)
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial] at hs
    exact hs
  by_cases hdeg : P.natDegree < n + 1
  · have hP0 : ∑ m ∈ Finset.range (P.natDegree + 1),
        Polynomial.C (P.coeff m) * Polynomial.X ^ m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmn : m ≤ n := by rw [Finset.mem_range] at hm; omega
      rw [hzero m hmn, map_zero, zero_mul]
    have hIco : Finset.Ico (n + 1) (P.natDegree + 1) = ∅ :=
      Finset.Ico_eq_empty_of_le (by omega)
    calc
      P = ∑ m ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff m) * Polynomial.X ^ m := hP
      _ = 0 := hP0
      _ = ∑ m ∈ Finset.Ico (n + 1) (P.natDegree + 1),
            Polynomial.X ^ (n + 1) *
              (Polynomial.C (P.coeff m) * Polynomial.X ^ (m - (n + 1))) := by
          rw [hIco, Finset.sum_empty]
  · have hlow : ∑ m ∈ Finset.Ico 0 (n + 1), Polynomial.C (P.coeff m) * Polynomial.X ^ m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [hzero m (by rw [Finset.mem_Ico] at hm; omega), map_zero, zero_mul]
    conv_lhs => rw [hP, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le (n + 1)) (by omega), hlow, zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : n + 1 ≤ m := (Finset.mem_Ico.mp hm).1
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hmn]

private lemma coeff_expDivX_pow (k n : ℕ) :
    (-1 : ℚ) ^ k * PowerSeries.coeff n (expDivX ^ k) =
      (1 / ((n + k).factorial : ℚ)) *
        ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (k.choose j : ℚ) * (j : ℚ) ^ (n + k) := by
  have hmul :
      (PowerSeries.X ^ k * expDivX ^ k : PowerSeries ℚ) = (PowerSeries.exp ℚ - 1) ^ k := by
    rw [← mul_pow, X_mul_expDivX]
  have hc : PowerSeries.coeff n (expDivX ^ k) =
      PowerSeries.coeff (n + k) ((PowerSeries.exp ℚ - 1) ^ k) := by
    rw [← hmul, PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left k n),
      Nat.add_sub_cancel]
  rw [hc, ← PowerSeries.coeff_C_mul]
  have hneg : PowerSeries.C ((-1 : ℚ) ^ k) * (PowerSeries.exp ℚ - 1) ^ k =
      (1 - PowerSeries.exp ℚ) ^ k := by
    rw [map_pow, ← mul_pow]
    have h1 : PowerSeries.C (-1 : ℚ) * (PowerSeries.exp ℚ - 1) = 1 - PowerSeries.exp ℚ := by
      rw [map_neg, map_one]; ring
    rw [h1]
  rw [hneg, sub_eq_add_neg, add_pow, map_sum, ← Finset.sum_range_reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : k + 1 - 1 - j = k - j := by omega
  have hsub2 : k - (k - j) = j := by omega
  have hpowneg : (-PowerSeries.exp ℚ) ^ j =
      PowerSeries.C ((-1 : ℚ) ^ j) * PowerSeries.exp ℚ ^ j := by
    rw [neg_eq_neg_one_mul, mul_pow, show (-1 : PowerSeries ℚ) = PowerSeries.C (-1) by simp,
      ← map_pow]
  rw [hsub, hsub2, one_pow, one_mul, Nat.choose_symm hjk, hpowneg,
    PowerSeries.exp_pow_eq_rescale_exp, show ((k.choose j : ℕ) : PowerSeries ℚ) =
      PowerSeries.C ((k.choose j : ℕ) : ℚ) by simp, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- The Srivastava--Todorov explicit closed-form representation of higher-order Bernoulli numbers
for all orders $l \in \mathbb{N}$ and indices $n \in \mathbb{N}$:
$$B_n^{(l)} = \sum_{k=0}^n \binom{l + n}{n - k} \binom{l + k - 1}{k} \frac{n!}{(n + k)!}
\sum_{j=0}^k (-1)^j \binom{k}{j} j^{n + k}.$$ -/
theorem higherOrderBernoulli_eq_srivastavaTodorov (l n : ℕ) :
    higherOrderBernoulli l n =
      ∑ k ∈ Finset.range (n + 1),
        (((l + n).choose (n - k) : ℚ) * ((l + k - 1).choose k : ℚ) *
          ((n.factorial : ℚ) / ((n + k).factorial : ℚ)) *
          ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (k.choose j : ℚ) * (j : ℚ) ^ (n + k)) := by
  cases l with
  | zero =>
    rw [higherOrderBernoulli_zero_left]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      cases k with
      | zero => simp [zero_pow (Nat.succ_ne_zero m)]
      | succ k => simp
  | succ l₀ =>
    let U : PowerSeries ℚ := expDivX - 1
    have hU0 : PowerSeries.constantCoeff U = 0 := by simp [U, expDivX]
    have h1U : 1 + U = expDivX := by ring
    obtain ⟨Q, hQ⟩ := srivastava_trunc_mul l₀ n
    have hpoly := congrArg (Polynomial.aeval U) hQ
    rw [map_sub, map_one, map_mul, map_mul, map_pow, map_pow, map_add, map_one,
      Polynomial.aeval_X, h1U, ← srivastava_poly_eq l₀ n] at hpoly
    have haeval_S :
        Polynomial.aeval U (∑ k ∈ Finset.range (n + 1),
          Polynomial.C (((l₀ + 1 + n).choose (n - k) : ℚ) * ((l₀ + k).choose k : ℚ) *
            (-1 : ℚ) ^ k) * (1 + Polynomial.X) ^ k) =
          ∑ k ∈ Finset.range (n + 1),
            PowerSeries.C (((l₀ + 1 + n).choose (n - k) : ℚ) * ((l₀ + k).choose k : ℚ) *
              (-1 : ℚ) ^ k) * expDivX ^ k := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, map_add, map_one, Polynomial.aeval_X, h1U]
      rfl
    rw [haeval_S] at hpoly
    have hdiff :
        (∑ k ∈ Finset.range (n + 1),
          PowerSeries.C (((l₀ + 1 + n).choose (n - k) : ℚ) * ((l₀ + k).choose k : ℚ) *
            (-1 : ℚ) ^ k) * expDivX ^ k) - bernoulliPowerSeries ℚ ^ (l₀ + 1) =
          U ^ (n + 1) * (Polynomial.aeval U Q * bernoulliPowerSeries ℚ ^ (l₀ + 1)) := by
      have hinv : expDivX ^ (l₀ + 1) * bernoulliPowerSeries ℚ ^ (l₀ + 1) = 1 := by
        rw [← mul_pow, mul_comm, bernoulliPowerSeries_mul_expDivX, one_pow]
      calc
        _ = (∑ k ∈ Finset.range (n + 1),
              PowerSeries.C (((l₀ + 1 + n).choose (n - k) : ℚ) * ((l₀ + k).choose k : ℚ) *
                (-1 : ℚ) ^ k) * expDivX ^ k) *
              (expDivX ^ (l₀ + 1) * bernoulliPowerSeries ℚ ^ (l₀ + 1)) -
            bernoulliPowerSeries ℚ ^ (l₀ + 1) := by rw [hinv, mul_one]
        _ = ((∑ k ∈ Finset.range (n + 1),
              PowerSeries.C (((l₀ + 1 + n).choose (n - k) : ℚ) * ((l₀ + k).choose k : ℚ) *
                (-1 : ℚ) ^ k) * expDivX ^ k) * expDivX ^ (l₀ + 1) - 1) *
              bernoulliPowerSeries ℚ ^ (l₀ + 1) := by ring
        _ = U ^ (n + 1) * (Polynomial.aeval U Q * bernoulliPowerSeries ℚ ^ (l₀ + 1)) := by
              rw [hpoly]; ring
    have hcoeff_zero :
        PowerSeries.coeff n (U ^ (n + 1) *
          (Polynomial.aeval U Q * bernoulliPowerSeries ℚ ^ (l₀ + 1))) = 0 := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hpn : p.1 < n + 1 := by have := Finset.mem_antidiagonal.mp hp; omega
      rw [coeff_pow_eq_zero_of_constantCoeff_zero hU0 hpn, zero_mul]
    have hc := congrArg (PowerSeries.coeff n) hdiff
    rw [map_sub, hcoeff_zero, sub_eq_zero] at hc
    rw [higherOrderBernoulli_def, ← hc, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, show l₀ + 1 + k - 1 = l₀ + k by omega]
    calc
      (n.factorial : ℚ) * (((l₀ + 1 + n).choose (n - k) : ℚ) * ((l₀ + k).choose k : ℚ) *
          (-1 : ℚ) ^ k * PowerSeries.coeff n (expDivX ^ k))
          = ((l₀ + 1 + n).choose (n - k) : ℚ) * ((l₀ + k).choose k : ℚ) * (n.factorial : ℚ) *
              ((-1 : ℚ) ^ k * PowerSeries.coeff n (expDivX ^ k)) := by ring
      _ = ((l₀ + 1 + n).choose (n - k) : ℚ) * ((l₀ + k).choose k : ℚ) *
            ((n.factorial : ℚ) / ((n + k).factorial : ℚ)) *
            ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (k.choose j : ℚ) * (j : ℚ) ^ (n + k) := by
          rw [coeff_expDivX_pow]; ring

end SrivastavaTodorov

/-! ### 2. Residue coefficients `bCoeff`, Stirling relation, and `dEval` -/

section BCoeffAndStirling

/-- The residue coefficient
$b_j^{(l)} = \frac{(-1)^{l - j}}{(l - j)!} B_{l - j}^{(l)} \in \mathbb{Q}$ for $1 \le j \le l$,
extended by $0$ outside $1 \le j \le l$. -/
noncomputable def bCoeff (l j : ℕ) : ℚ :=
  if 1 ≤ j ∧ j ≤ l then
    (-1 : ℚ) ^ (l - j) / ((l - j).factorial : ℚ) * higherOrderBernoulli l (l - j)
  else 0

/-- Definitional formula for `bCoeff`. -/
theorem bCoeff_def (l j : ℕ) :
    bCoeff l j =
      if 1 ≤ j ∧ j ≤ l then
        (-1 : ℚ) ^ (l - j) / ((l - j).factorial : ℚ) * higherOrderBernoulli l (l - j)
      else 0 := by rfl

/-- Boundary vanishing `bCoeff 0 j = 0`. -/
@[simp, grind =]
theorem bCoeff_zero_left (j : ℕ) : bCoeff 0 j = 0 := by rw [bCoeff_def, ite_eq_right (by omega)]

/-- Boundary vanishing `bCoeff l 0 = 0`. -/
@[simp, grind =]
theorem bCoeff_zero_right (l : ℕ) : bCoeff l 0 = 0 := by rw [bCoeff_def, ite_eq_right (by omega)]

/-- Coefficients `bCoeff l j` vanish above the diagonal ($l < j$). -/
theorem bCoeff_eq_zero_of_lt {l j : ℕ} (h : l < j) : bCoeff l j = 0 := by
  rw [bCoeff_def, ite_eq_right (by omega)]

/-- Explicit formula for `bCoeff l j` when $1 \le j \le l$. -/
theorem bCoeff_apply_of_le {l j : ℕ} (hj : 1 ≤ j) (hjl : j ≤ l) :
    bCoeff l j =
      (-1 : ℚ) ^ (l - j) / ((l - j).factorial : ℚ) * higherOrderBernoulli l (l - j) := by
  rw [bCoeff_def, ite_eq_left ⟨hj, hjl⟩]

private lemma derivative_log_rat :
    PowerSeries.derivative (PowerSeries.log ℚ) = PowerSeries.binomialSeries ℚ (-1 : ℚ) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_log,
    ite_eq_right (Nat.succ_ne_zero n), PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
    Algebra.algebraMap_self, RingHom.id_apply]
  have hneg : (-1 : ℚ) = ((Int.castRingHom ℚ) (-1 : ℤ)) := by simp
  rw [hneg, ← Ring.map_choose (Int.castRingHom ℚ) (-1 : ℤ) n, Ring.choose_neg (1 : ℤ) n]
  simp only [Nat.cast_one, add_sub_cancel_left, Ring.choose_natCast, Nat.choose_self,
    Units.smul_def, Int.cast_negOnePow_natCast, zsmul_one, eq_intCast, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hpow : (-1 : ℚ) ^ (n + 1 + 1) = (-1 : ℚ) ^ n := by rw [add_assoc, pow_add]; norm_num
  rw [hpow]
  push_cast
  field_simp

/-- Key Stirling identity relating `bCoeff l j` to unsigned Stirling numbers of the first kind:
$$(l - 1)!\, b_j^{(l)} = (j - 1)!\, \genfrac{[}{]}{0pt}{}{l}{j} \qquad (1 \le j \le l).$$ -/
theorem factorial_mul_bCoeff_eq_factorial_mul_stirlingFirst (l j : ℕ)
    (hj : 1 ≤ j) (hjl : j ≤ l) :
    ((l - 1).factorial : ℚ) * bCoeff l j =
      ((j - 1).factorial : ℚ) * (Nat.stirlingFirst l j : ℚ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hjl
  have hsub1 : n + (k + 1) - (k + 1) = n := by omega
  have hsub2 : n + (k + 1) - 1 = n + k := by omega
  have hsub3 : k + 1 - 1 = k := by omega
  rw [bCoeff_apply_of_le (by omega) (by omega), hsub1, hsub2, hsub3]
  have hnc := PowerSeries.factorial_smul_coeff_logOverX_pow_mul_binomialSeries
    (R := ℚ) k n (-1 : ℚ)
  have hadd : n + k + 1 = n + (k + 1) := by omega
  rw [neg_add_cancel, Polynomial.aeval_higherOrderBernoulli_zero, Algebra.algebraMap_self,
    RingHom.id_apply, smul_eq_mul, hadd] at hnc
  have hlog : (PowerSeries.log ℚ) ^ (k + 1) =
      ((k + 1).factorial : ℚ) • PowerSeries.stirlingFirstPow ℚ (k + 1) :=
    PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow (k + 1)
  have hderiv := congrArg (PowerSeries.derivative (R := ℚ)) hlog
  rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, Derivation.map_smul,
    derivative_log_rat, ← PowerSeries.X_mul_logOverX (R := ℚ), mul_pow, mul_assoc] at hderiv
  have hc := congrArg (PowerSeries.coeff (n + k)) hderiv
  rw [PowerSeries.coeff_natCast_mul, mul_assoc (PowerSeries.X ^ k), PowerSeries.coeff_X_pow_mul',
    ite_eq_left (Nat.le_add_left k n), Nat.add_sub_cancel, PowerSeries.coeff_smul, smul_eq_mul,
    PowerSeries.coeff_derivative, PowerSeries.coeff_stirlingFirstPow,
    Algebra.algebraMap_self, RingHom.id_apply] at hc
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hcoeff_val :
      PowerSeries.coeff n
          (PowerSeries.logOverX ℚ ^ k * PowerSeries.binomialSeries ℚ (-1 : ℚ)) =
        higherOrderBernoulli (n + (k + 1)) n / (n.factorial : ℚ) := by
    rw [← hnc, mul_div_cancel_left₀ _ hn0]
  have hmul_val :
      ((k + 1 : ℕ) : ℚ) * (higherOrderBernoulli (n + (k + 1)) n / (n.factorial : ℚ)) =
        ((k + 1).factorial : ℚ) * ((Nat.signedStirlingFirst (n + k + 1) (k + 1) : ℚ) /
          ((n + k + 1).factorial : ℚ) * (((n + k : ℕ) : ℚ) + 1)) := by
    rw [← hcoeff_val]
    exact hc
  have hfact_lhs : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfact_rhs : ((n + k + 1).factorial : ℚ) =
      ((n + k + 1 : ℕ) : ℚ) * ((n + k).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hdiv_eq :
      higherOrderBernoulli (n + (k + 1)) n / (n.factorial : ℚ) =
        (k.factorial : ℚ) * (Nat.signedStirlingFirst (n + (k + 1)) (k + 1) : ℚ) /
          ((n + k).factorial : ℚ) := by
    rw [hfact_lhs, hfact_rhs, hadd] at hmul_val
    have hnk0 : ((n + k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnk10 : ((n + k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hadd' : ((n + k : ℕ) : ℚ) + 1 = ((n + (k + 1) : ℕ) : ℚ) := by push_cast; ring
    rw [hadd'] at hmul_val
    field_simp [hk1, hnk0, hnk10] at hmul_val ⊢
    linear_combination hmul_val
  have hstirl : (-1 : ℚ) ^ n * (Nat.signedStirlingFirst (n + (k + 1)) (k + 1) : ℚ) =
      (Nat.stirlingFirst (n + (k + 1)) (k + 1) : ℚ) := by
    rw [Nat.signedStirlingFirst_def, hsub1]; push_cast
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hnk0 : ((n + k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc
    ((n + k).factorial : ℚ) * ((-1 : ℚ) ^ n / (n.factorial : ℚ) *
        higherOrderBernoulli (n + (k + 1)) n)
        = ((n + k).factorial : ℚ) * (-1 : ℚ) ^ n *
            (higherOrderBernoulli (n + (k + 1)) n / (n.factorial : ℚ)) := by ring
    _ = ((n + k).factorial : ℚ) * (-1 : ℚ) ^ n *
          ((k.factorial : ℚ) * (Nat.signedStirlingFirst (n + (k + 1)) (k + 1) : ℚ) /
            ((n + k).factorial : ℚ)) := by rw [hdiv_eq]
    _ = (k.factorial : ℚ) *
          ((-1 : ℚ) ^ n * (Nat.signedStirlingFirst (n + (k + 1)) (k + 1) : ℚ)) := by
          field_simp [hnk0]
    _ = (k.factorial : ℚ) * (Nat.stirlingFirst (n + (k + 1)) (k + 1) : ℚ) := by rw [hstirl]

/-- Division form of the Stirling relation for `bCoeff l j` across all $l \in \mathbb{N}$ and
$1 \le j$. -/
theorem bCoeff_eq_factorial_mul_stirlingFirst_div {l j : ℕ} (hj : 1 ≤ j) :
    bCoeff l j =
      ((j - 1).factorial : ℚ) * (Nat.stirlingFirst l j : ℚ) / ((l - 1).factorial : ℚ) := by
  by_cases hjl : j ≤ l
  · have h := factorial_mul_bCoeff_eq_factorial_mul_stirlingFirst l j hj hjl
    have hl0 : ((l - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact eq_div_of_mul_eq hl0 (by rw [mul_comm]; exact h)
  · have hlj : l < j := by omega
    rw [bCoeff_eq_zero_of_lt hlj, Nat.stirlingFirst_eq_zero_of_lt hlj, Nat.cast_zero, mul_zero,
      zero_div]

/-- Diagonal boundary value $b_l^{(l)} = 1$ for $l \ge 1$. -/
@[simp, grind =]
theorem bCoeff_self (l : ℕ) (hl : 1 ≤ l) : bCoeff l l = 1 := by
  rw [bCoeff_eq_factorial_mul_stirlingFirst_div hl, Nat.stirlingFirst_self, Nat.cast_one,
    mul_one, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- First-column boundary value $b_1^{(l)} = 1$ for $l \ge 1$. -/
@[simp, grind =]
theorem bCoeff_one_right (l : ℕ) (hl : 1 ≤ l) : bCoeff l 1 = 1 := by
  obtain ⟨l₀, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [bCoeff_eq_factorial_mul_stirlingFirst_div le_rfl, Nat.sub_self,
    Nat.factorial_zero, Nat.cast_one, one_mul, Nat.add_sub_cancel, Nat.stirlingFirst_one_right,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- The residue polynomial evaluation
$D_l(z) = -\sum_{j=1}^l \frac{b_j^{(l)}}{z^j}$ at $z \in \mathbb{C}$. -/
noncomputable def dEval (l : ℕ) (z : ℂ) : ℂ :=
  - ∑ j ∈ Finset.Icc 1 l, (bCoeff l j : ℂ) / z ^ j

/-- Definitional formula for `dEval`. -/
theorem dEval_def (l : ℕ) (z : ℂ) :
    dEval l z = - ∑ j ∈ Finset.Icc 1 l, (bCoeff l j : ℂ) / z ^ j := by rfl

/-- Boundary evaluation `dEval 0 z = 0`. -/
@[simp, grind =]
theorem dEval_zero (z : ℂ) : dEval 0 z = 0 := by simp [dEval_def]

/-! #### Explicit `bCoeff` and `dEval` evaluations for $1 \le l \le 7$ -/

/-- Explicit closed value $b_2^{(3)} = 3/2$. -/
theorem bCoeff_three_two : bCoeff 3 2 = 3 / 2 := by
  rw [bCoeff_eq_factorial_mul_stirlingFirst_div (by omega)]; norm_num [Nat.stirlingFirst]

/-- Explicit closed value $b_2^{(4)} = 11/6$. -/
theorem bCoeff_four_two : bCoeff 4 2 = 11 / 6 := by
  rw [bCoeff_eq_factorial_mul_stirlingFirst_div (by omega)]; norm_num [Nat.stirlingFirst]

/-- Explicit closed value $b_3^{(4)} = 2$. -/
theorem bCoeff_four_three : bCoeff 4 3 = 2 := by
  rw [bCoeff_eq_factorial_mul_stirlingFirst_div (by omega)]; norm_num [Nat.stirlingFirst]

/-- Explicit closed value $b_2^{(5)} = 25/12$. -/
theorem bCoeff_five_two : bCoeff 5 2 = 25 / 12 := by
  rw [bCoeff_eq_factorial_mul_stirlingFirst_div (by omega)]; norm_num [Nat.stirlingFirst]

/-- Explicit closed value $b_3^{(5)} = 35/12$. -/
theorem bCoeff_five_three : bCoeff 5 3 = 35 / 12 := by
  rw [bCoeff_eq_factorial_mul_stirlingFirst_div (by omega)]; norm_num [Nat.stirlingFirst]

/-- Explicit closed value $b_4^{(5)} = 5/2$. -/
theorem bCoeff_five_four : bCoeff 5 4 = 5 / 2 := by
  rw [bCoeff_eq_factorial_mul_stirlingFirst_div (by omega)]; norm_num [Nat.stirlingFirst]

/-- Explicit closed value $b_2^{(6)} = 137/60$. -/
theorem bCoeff_six_two : bCoeff 6 2 = 137 / 60 := by
  rw [bCoeff_eq_factorial_mul_stirlingFirst_div (by omega)]; norm_num [Nat.stirlingFirst]

/-- Explicit closed value $b_3^{(6)} = 15/4$. -/
theorem bCoeff_six_three : bCoeff 6 3 = 15 / 4 := by
  rw [bCoeff_eq_factorial_mul_stirlingFirst_div (by omega)]; norm_num [Nat.stirlingFirst]

/-- Explicit closed value $b_4^{(6)} = 17/4$. -/
theorem bCoeff_six_four : bCoeff 6 4 = 17 / 4 := by
  rw [bCoeff_eq_factorial_mul_stirlingFirst_div (by omega)]; norm_num [Nat.stirlingFirst]

/-- Explicit closed value $b_5^{(6)} = 3$. -/
theorem bCoeff_six_five : bCoeff 6 5 = 3 := by
  rw [bCoeff_eq_factorial_mul_stirlingFirst_div (by omega)]; norm_num [Nat.stirlingFirst]

/-- Explicit closed value $b_2^{(7)} = 49/20$. -/
theorem bCoeff_seven_two : bCoeff 7 2 = 49 / 20 := by
  rw [bCoeff_eq_factorial_mul_stirlingFirst_div (by omega)]; norm_num [Nat.stirlingFirst]

/-- Explicit closed value $b_3^{(7)} = 203/45$. -/
theorem bCoeff_seven_three : bCoeff 7 3 = 203 / 45 := by
  rw [bCoeff_eq_factorial_mul_stirlingFirst_div (by omega)]; norm_num [Nat.stirlingFirst]

/-- Explicit closed value $b_4^{(7)} = 49/8$. -/
theorem bCoeff_seven_four : bCoeff 7 4 = 49 / 8 := by
  rw [bCoeff_eq_factorial_mul_stirlingFirst_div (by omega)]; norm_num [Nat.stirlingFirst]

/-- Explicit closed value $b_5^{(7)} = 35/6$. -/
theorem bCoeff_seven_five : bCoeff 7 5 = 35 / 6 := by
  rw [bCoeff_eq_factorial_mul_stirlingFirst_div (by omega)]; norm_num [Nat.stirlingFirst]

/-- Explicit closed value $b_6^{(7)} = 7/2$. -/
theorem bCoeff_seven_six : bCoeff 7 6 = 7 / 2 := by
  rw [bCoeff_eq_factorial_mul_stirlingFirst_div (by omega)]; norm_num [Nat.stirlingFirst]

/-- Explicit closed formula for `dEval 1 z`. -/
theorem dEval_one (z : ℂ) : dEval 1 z = -(1 / z) := by
  rw [dEval_def, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, bCoeff_self 1 le_rfl]
  simp

/-- Explicit closed formula for `dEval 2 z`. -/
theorem dEval_two (z : ℂ) : dEval 2 z = -(1 / z ^ 2 + 1 / z) := by
  rw [dEval_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    bCoeff_one_right 2 (by omega), bCoeff_self 2 (by omega)]
  push_cast; ring

/-- Explicit closed formula for `dEval 3 z`. -/
theorem dEval_three (z : ℂ) :
    dEval 3 z = -(1 / 2 : ℂ) * (2 / z ^ 3 + 3 / z ^ 2 + 2 / z) := by
  rw [dEval_def, show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), bCoeff_one_right 3 (by omega), bCoeff_three_two,
    bCoeff_self 3 (by omega)]
  push_cast; ring

/-- Explicit closed formula for `dEval 4 z`. -/
theorem dEval_four (z : ℂ) :
    dEval 4 z = -(1 / 6 : ℂ) * (6 / z ^ 4 + 12 / z ^ 3 + 11 / z ^ 2 + 6 / z) := by
  rw [dEval_def, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), bCoeff_one_right 4 (by omega),
    bCoeff_four_two, bCoeff_four_three, bCoeff_self 4 (by omega)]
  push_cast; ring

/-- Explicit closed formula for `dEval 5 z`. -/
theorem dEval_five (z : ℂ) :
    dEval 5 z =
      -(1 / 24 : ℂ) * (24 / z ^ 5 + 60 / z ^ 4 + 70 / z ^ 3 + 50 / z ^ 2 + 24 / z) := by
  rw [dEval_def, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    bCoeff_one_right 5 (by omega), bCoeff_five_two, bCoeff_five_three, bCoeff_five_four,
    bCoeff_self 5 (by omega)]
  push_cast; ring

/-- Explicit closed formula for `dEval 6 z`. -/
theorem dEval_six (z : ℂ) :
    dEval 6 z =
      -(1 / 120 : ℂ) *
        (120 / z ^ 6 + 360 / z ^ 5 + 510 / z ^ 4 + 450 / z ^ 3 + 274 / z ^ 2 + 120 / z) := by
  rw [dEval_def, show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), bCoeff_one_right 6 (by omega),
    bCoeff_six_two, bCoeff_six_three, bCoeff_six_four, bCoeff_six_five, bCoeff_self 6 (by omega)]
  push_cast; ring

/-- Explicit closed formula for `dEval 7 z`. -/
theorem dEval_seven (z : ℂ) :
    dEval 7 z =
      -(1 / 720 : ℂ) *
        (720 / z ^ 7 + 2520 / z ^ 6 + 4200 / z ^ 5 + 4410 / z ^ 4 + 3248 / z ^ 3 +
          1764 / z ^ 2 + 720 / z) := by
  rw [dEval_def, show Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    bCoeff_one_right 7 (by omega), bCoeff_seven_two, bCoeff_seven_three, bCoeff_seven_four,
    bCoeff_seven_five, bCoeff_seven_six, bCoeff_self 7 (by omega)]
  push_cast; ring

end BCoeffAndStirling

end Papers.arxiv_2308_12521
