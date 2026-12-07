module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ahmet Daşdemir and Ahmet Emin, "Fibonacci or Lucas numbers that are products of two Lucas numbers
or two Fibonacci numbers", arXiv:2312.02577 (v1), https://arxiv.org/abs/2312.02577. Original paper
copyright (c) 2023 Ahmet Daşdemir and Ahmet Emin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lucas Numbers, Binet Bounds, and Consecutive Fibonacci–Lucas Sandwich Inequalities

This module provides the self-contained Lucas number sequence (`Papers.arxiv_2312_02577.lucas`)
and elementary Fibonacci–Lucas identities and inequalities used in
`Papers.arxiv_2312_02577.BasicTools` and `Papers.arxiv_2312_02577.MainResults`:

* Recursive definition $L_0 = 2$, $L_1 = 1$, $L_{n+2} = L_n + L_{n+1}$, positivity, strict
  monotonicity on $n \ge 1$, global injectivity on $\mathbb{N}$, and the relation
  $L_{n+1} = F_n + F_{n+2}$.
* Binet formulas $F_n = (\alpha^n - \beta^n) / (\alpha - \beta)$ (`coe_fib_eq_div_sub`) and
  $L_n = \alpha^n + \beta^n$ (`coe_lucas_eq`), conjugate identities
  $|\beta| = \alpha^{-1}$ (`abs_goldenConj_eq_inv_goldenRatio`),
  $|\beta|^{-k} = \alpha^k$ (`abs_goldenConj_zpow_neg`), and
  $\log|\beta| = -\log\alpha$ (`log_abs_goldenConj`), and sharp golden-ratio / conjugate power
  bounds for $F_n$ and $L_n$.
* Product identities $L_m L_n = L_{m+n} + (-1)^m L_{n-m}$ and
  $5 F_m F_n = L_{m+n} - (-1)^m L_{n-m}$ ($m \le n$), yielding the consecutive Fibonacci–Lucas
  sandwich inequalities that classify all solutions to $F_k = L_m L_n$ and $L_k = F_m F_n$.
-/

public section

namespace Papers.arxiv_2312_02577

/-! ### Lucas Numbers and Elementary Recurrence Properties -/

/-- The `n`-th Lucas number $L_n$, defined recursively by $L_0 = 2$, $L_1 = 1$, and
$L_{n+2} = L_n + L_{n+1}$. -/
@[expose] def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas n + lucas (n + 1)

/-- The $0$-th Lucas number is $L_0 = 2$. -/
@[simp]
theorem lucas_zero : lucas 0 = 2 := rfl

/-- The $1$-st Lucas number is $L_1 = 1$. -/
@[simp]
theorem lucas_one : lucas 1 = 1 := rfl

/-- The $2$-nd Lucas number is $L_2 = 3$. -/
@[simp]
theorem lucas_two : lucas 2 = 3 := rfl

/-- Recurrence relation $L_{n+2} = L_n + L_{n+1}$. -/
theorem lucas_add_two (n : ℕ) : lucas (n + 2) = lucas n + lucas (n + 1) := rfl

/-- Every Lucas number is strictly positive. -/
theorem lucas_pos (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih0 ih1 =>
    rw [lucas_add_two]
    omega

/-- For every $n \in \mathbb{N}$, $L_{n+1} = F_n + F_{n+2}$. -/
theorem lucas_succ_eq_fib_add_fib (n : ℕ) :
    lucas (n + 1) = Nat.fib n + Nat.fib (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih0 ih1 =>
    have hf0 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have hf2 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
    rw [show n + 2 + 1 = n + 1 + 2 by omega, lucas_add_two, ih0, ih1,
      show n + 1 + 2 = n + 3 by omega, show n + 2 + 2 = n + 4 by omega]
    omega

/-- For $n \ge 1$, the Lucas sequence is strictly increasing: $L_n < L_{n+1}$. -/
theorem lucas_lt_lucas_succ {n : ℕ} (hn : 1 ≤ n) : lucas n < lucas (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 1 + 1 = m + 2 by omega, lucas_add_two]
  have hpos := lucas_pos m
  omega

/-- On positive indices ($1 \le m < n$), the Lucas sequence is strictly increasing. -/
theorem lucas_lt_lucas {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) : lucas m < lucas n := by
  induction hmn with
  | refl => exact lucas_lt_lucas_succ hm
  | step hlt ih =>
    have hk : 1 ≤ _ := le_trans hm (le_of_lt hlt)
    exact lt_trans ih (lucas_lt_lucas_succ hk)

/-- On positive indices ($1 \le m \le n$), the Lucas sequence is monotone. -/
theorem lucas_le_lucas {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : lucas m ≤ lucas n := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · exact (lucas_lt_lucas hm hlt).le

/-- The Lucas sequence `lucas : ℕ → ℕ` is globally injective on $\mathbb{N}$. -/
theorem lucas_injective : Function.Injective lucas := by
  intro m n h
  rcases m with _ | m
  · rcases n with _ | _ | n
    · rfl
    · simp at h
    · have hge : lucas 2 ≤ lucas (n + 1 + 1) := lucas_le_lucas (by omega) (by omega)
      simp at h hge
      omega
  · rcases n with _ | n
    · rcases m with _ | m
      · simp at h
      · have hge : lucas 2 ≤ lucas (m + 1 + 1) := lucas_le_lucas (by omega) (by omega)
        simp at h hge
        omega
    · rcases lt_trichotomy (m + 1) (n + 1) with hlt | heq | hgt
      · exact absurd h (ne_of_lt (lucas_lt_lucas (by omega) hlt))
      · exact heq
      · exact absurd h (ne_of_gt (lucas_lt_lucas (by omega) hgt))

/-! ### Binet Formulas and Golden-Ratio / Conjugate Bounds -/

/-- Binet's formula for Fibonacci numbers in the form
$F_n = (\alpha^n - \beta^n) / (\alpha - \beta)$. -/
theorem coe_fib_eq_div_sub (n : ℕ) :
    (Nat.fib n : ℝ) =
      (Real.goldenRatio ^ n - Real.goldenConj ^ n) / (Real.goldenRatio - Real.goldenConj) := by
  rw [Real.goldenRatio_sub_goldenConj, Real.coe_fib_eq]

/-- Binet's formula for Lucas numbers: $L_n = \alpha^n + \beta^n$. -/
theorem coe_lucas_eq (n : ℕ) :
    (lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    rw [lucas_one, Nat.cast_one, pow_one, pow_one, Real.goldenRatio_add_goldenConj]
  | more n ih0 ih1 =>
    rw [lucas_add_two, Nat.cast_add, ih0, ih1]
    have hφ : Real.goldenRatio ^ (n + 2) = Real.goldenRatio ^ n + Real.goldenRatio ^ (n + 1) := by
      calc Real.goldenRatio ^ (n + 2)
          = Real.goldenRatio ^ n * Real.goldenRatio ^ 2 := by ring
        _ = Real.goldenRatio ^ n * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
        _ = Real.goldenRatio ^ n + Real.goldenRatio ^ (n + 1) := by ring
    have hψ : Real.goldenConj ^ (n + 2) = Real.goldenConj ^ n + Real.goldenConj ^ (n + 1) := by
      calc Real.goldenConj ^ (n + 2)
          = Real.goldenConj ^ n * Real.goldenConj ^ 2 := by ring
        _ = Real.goldenConj ^ n * (Real.goldenConj + 1) := by rw [Real.goldenConj_sq]
        _ = Real.goldenConj ^ n + Real.goldenConj ^ (n + 1) := by ring
    linarith

/-- The absolute value of the golden conjugate equals the reciprocal of the golden ratio:
$|\beta| = \alpha^{-1}$. -/
theorem abs_goldenConj_eq_inv_goldenRatio : |Real.goldenConj| = Real.goldenRatio⁻¹ := by
  rw [abs_of_neg Real.goldenConj_neg, ← Real.inv_goldenRatio]

/-- For every integer $k \in \mathbb{Z}$, $|\beta|^{-k} = \alpha^k$. -/
theorem abs_goldenConj_zpow_neg (k : ℤ) :
    |Real.goldenConj| ^ (-k) = Real.goldenRatio ^ k := by
  rw [abs_goldenConj_eq_inv_goldenRatio, inv_zpow, zpow_neg, inv_inv]

/-- $\log |\beta| = -\log \alpha$. -/
theorem log_abs_goldenConj : Real.log |Real.goldenConj| = -Real.log Real.goldenRatio := by
  rw [abs_goldenConj_eq_inv_goldenRatio, Real.log_inv]

private lemma goldenRatio_zpow_add_two (k : ℤ) :
    Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by
  have hne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  calc Real.goldenRatio ^ (k + 2)
      = Real.goldenRatio ^ k * Real.goldenRatio ^ (2 : ℤ) := zpow_add₀ hne k 2
    _ = Real.goldenRatio ^ k * (Real.goldenRatio + 1) := by
        rw [zpow_two, ← sq, Real.goldenRatio_sq]
    _ = Real.goldenRatio ^ k + Real.goldenRatio ^ k * Real.goldenRatio ^ (1 : ℤ) := by
        rw [zpow_one]; ring
    _ = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by
        rw [← zpow_add₀ hne k 1]

/-- For every $n \ge 1$, $\alpha^{n - 2} \le F_n$. -/
theorem goldenRatio_zpow_sub_two_le_fib {n : ℕ} (hn : 1 ≤ n) :
    Real.goldenRatio ^ ((n : ℤ) - 2) ≤ (Nat.fib n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [show (((0 + 1 : ℕ) : ℤ) - 2) = -1 by omega, zpow_neg_one, zero_add, Nat.fib_one,
      Nat.cast_one]
    exact inv_le_one_of_one_le₀ Real.one_lt_goldenRatio.le
  | one =>
    rw [show (((1 + 1 : ℕ) : ℤ) - 2) = 0 by omega, zpow_zero, show 1 + 1 = 2 from rfl, Nat.fib_two,
      Nat.cast_one]
  | more m ih0 ih1 =>
    have hfib : (Nat.fib (m + 2 + 1) : ℝ) = (Nat.fib (m + 1) : ℝ) + (Nat.fib (m + 1 + 1) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := m + 1)
    have hpow : Real.goldenRatio ^ (((m + 2 + 1 : ℕ) : ℤ) - 2) =
        Real.goldenRatio ^ (((m + 1 : ℕ) : ℤ) - 2) +
          Real.goldenRatio ^ (((m + 1 + 1 : ℕ) : ℤ) - 2) := by
      have h1 : (((m + 2 + 1 : ℕ) : ℤ) - 2) = (((m + 1 : ℕ) : ℤ) - 2) + 2 := by omega
      have h2 : (((m + 1 + 1 : ℕ) : ℤ) - 2) = (((m + 1 : ℕ) : ℤ) - 2) + 1 := by omega
      rw [h1, h2, goldenRatio_zpow_add_two]
    linarith

/-- For every $n \in \mathbb{N}$, $F_n \le \alpha^{n - 1}$. -/
theorem fib_le_goldenRatio_zpow_sub_one (n : ℕ) :
    (Nat.fib n : ℝ) ≤ Real.goldenRatio ^ ((n : ℤ) - 1) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Nat.fib_zero, Nat.cast_zero, show (((0 : ℕ) : ℤ) - 1) = -1 by omega]
    exact (zpow_pos Real.goldenRatio_pos (-1)).le
  | one =>
    rw [Nat.fib_one, Nat.cast_one, show (((1 : ℕ) : ℤ) - 1) = 0 by omega, zpow_zero]
  | more n ih0 ih1 =>
    have hfib : (Nat.fib (n + 2) : ℝ) = (Nat.fib n : ℝ) + (Nat.fib (n + 1) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := n)
    have hpow : Real.goldenRatio ^ (((n + 2 : ℕ) : ℤ) - 1) =
        Real.goldenRatio ^ ((n : ℤ) - 1) + Real.goldenRatio ^ (((n + 1 : ℕ) : ℤ) - 1) := by
      have h1 : (((n + 2 : ℕ) : ℤ) - 1) = ((n : ℤ) - 1) + 2 := by omega
      have h2 : (((n + 1 : ℕ) : ℤ) - 1) = ((n : ℤ) - 1) + 1 := by omega
      rw [h1, h2, goldenRatio_zpow_add_two]
    linarith

/-- For every $n \in \mathbb{N}$, $\alpha^{n - 1} \le L_n$. -/
theorem goldenRatio_zpow_sub_one_le_lucas (n : ℕ) :
    Real.goldenRatio ^ ((n : ℤ) - 1) ≤ (lucas n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [lucas_zero, show (((0 : ℕ) : ℤ) - 1) = -1 by omega, zpow_neg_one]
    exact (inv_le_one_of_one_le₀ Real.one_lt_goldenRatio.le).trans (by norm_num)
  | one =>
    rw [lucas_one, Nat.cast_one, sub_self, zpow_zero, Nat.cast_one]
  | more n ih0 ih1 =>
    have hluc : (lucas (n + 2) : ℝ) = (lucas n : ℝ) + (lucas (n + 1) : ℝ) := by
      exact_mod_cast lucas_add_two n
    have hpow : Real.goldenRatio ^ (((n + 2 : ℕ) : ℤ) - 1) =
        Real.goldenRatio ^ ((n : ℤ) - 1) + Real.goldenRatio ^ (((n + 1 : ℕ) : ℤ) - 1) := by
      have h1 : (((n + 2 : ℕ) : ℤ) - 1) = ((n : ℤ) - 1) + 2 := by omega
      have h2 : (((n + 1 : ℕ) : ℤ) - 1) = ((n : ℤ) - 1) + 1 := by omega
      rw [h1, h2, goldenRatio_zpow_add_two]
    linarith

/-- For every $n \in \mathbb{N}$, $L_n \le 2 \alpha^n$. -/
theorem lucas_le_two_mul_goldenRatio_pow (n : ℕ) :
    (lucas n : ℝ) ≤ 2 * Real.goldenRatio ^ n := by
  rw [coe_lucas_eq]
  have h1 : Real.goldenConj ^ n ≤ |Real.goldenConj| ^ n := by
    rw [← abs_pow]
    exact le_abs_self _
  have h2 : |Real.goldenConj| ^ n ≤ 1 := by
    rw [abs_goldenConj_eq_inv_goldenRatio]
    exact pow_le_one₀ (inv_nonneg.mpr Real.goldenRatio_pos.le)
      (inv_le_one_of_one_le₀ Real.one_lt_goldenRatio.le)
  have h3 : (1 : ℝ) ≤ Real.goldenRatio ^ n := one_le_pow₀ Real.one_lt_goldenRatio.le
  linarith

/-- For every $n \ge 1$, $L_n \le \alpha^{n + 1}$. -/
theorem lucas_le_goldenRatio_zpow_add_one {n : ℕ} (hn : 1 ≤ n) :
    (lucas n : ℝ) ≤ Real.goldenRatio ^ ((n : ℤ) + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [zero_add, lucas_one, Nat.cast_one, show (((1 : ℕ) : ℤ) + 1) = 2 by omega, zpow_two]
    have hgt : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
    nlinarith
  | one =>
    rw [show 1 + 1 = 2 from rfl, lucas_two, show (((2 : ℕ) : ℤ) + 1) = 3 by omega]
    have h3 : Real.goldenRatio ^ (3 : ℤ) = 2 * Real.goldenRatio + 1 := by
      rw [show (3 : ℤ) = 1 + 2 by norm_num, goldenRatio_zpow_add_two, zpow_one,
        show (1 + 1 : ℤ) = 2 by norm_num, zpow_two, ← sq, Real.goldenRatio_sq]
      ring
    rw [h3]
    push_cast
    linarith [Real.one_lt_goldenRatio]
  | more m ih0 ih1 =>
    have hluc : (lucas (m + 2 + 1) : ℝ) = (lucas (m + 1) : ℝ) + (lucas (m + 1 + 1) : ℝ) := by
      exact_mod_cast lucas_add_two (m + 1)
    have hpow : Real.goldenRatio ^ (((m + 2 + 1 : ℕ) : ℤ) + 1) =
        Real.goldenRatio ^ (((m + 1 : ℕ) : ℤ) + 1) +
          Real.goldenRatio ^ (((m + 1 + 1 : ℕ) : ℤ) + 1) := by
      have h1 : (((m + 2 + 1 : ℕ) : ℤ) + 1) = (((m + 1 : ℕ) : ℤ) + 1) + 2 := by omega
      have h2 : (((m + 1 + 1 : ℕ) : ℤ) + 1) = (((m + 1 : ℕ) : ℤ) + 1) + 1 := by omega
      rw [h1, h2, goldenRatio_zpow_add_two]
    linarith

/-- For every $n \in \mathbb{N}$, $F_n \le |\beta|^{-(n - 1)}$. -/
theorem fib_le_abs_goldenConj_zpow (n : ℕ) :
    (Nat.fib n : ℝ) ≤ |Real.goldenConj| ^ (-((n : ℤ) - 1)) := by
  rw [abs_goldenConj_zpow_neg]
  exact fib_le_goldenRatio_zpow_sub_one n

/-- For every $n \ge 1$, $|\beta|^{-(n - 2)} \le F_n$. -/
theorem abs_goldenConj_zpow_le_fib {n : ℕ} (hn : 1 ≤ n) :
    |Real.goldenConj| ^ (-((n : ℤ) - 2)) ≤ (Nat.fib n : ℝ) := by
  rw [abs_goldenConj_zpow_neg]
  exact goldenRatio_zpow_sub_two_le_fib hn

/-- For every $n \in \mathbb{N}$, $|\beta|^{-(n - 1)} \le L_n$. -/
theorem abs_goldenConj_zpow_le_lucas (n : ℕ) :
    |Real.goldenConj| ^ (-((n : ℤ) - 1)) ≤ (lucas n : ℝ) := by
  rw [abs_goldenConj_zpow_neg]
  exact goldenRatio_zpow_sub_one_le_lucas n

/-- For every $n \ge 1$, $L_n \le |\beta|^{-(n + 1)}$. -/
theorem lucas_le_abs_goldenConj_zpow {n : ℕ} (hn : 1 ≤ n) :
    (lucas n : ℝ) ≤ |Real.goldenConj| ^ (-((n : ℤ) + 1)) := by
  rw [abs_goldenConj_zpow_neg]
  exact lucas_le_goldenRatio_zpow_add_one hn

/-! ### Product Identities and Consecutive Fibonacci–Lucas Sandwich Inequalities -/

/-- For every $n \ge 2$, $F_{n+1} < L_n$. -/
theorem fib_succ_lt_lucas {n : ℕ} (hn : 2 ≤ n) : Nat.fib (n + 1) < lucas n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 = (m + 1) + 1 by omega, lucas_succ_eq_fib_add_fib,
    show m + 1 + 1 + 1 = m + 1 + 2 by omega]
  have hpos : 0 < Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
  omega

/-- For every $n \ge 3$, $L_n < F_{n+2}$. -/
theorem lucas_lt_fib_add_two {n : ℕ} (hn : 3 ≤ n) : lucas n < Nat.fib (n + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hL : lucas (m + 3) = Nat.fib (m + 2) + Nat.fib (m + 4) := by
    simpa using lucas_succ_eq_fib_add_fib (m + 2)
  have hF5 : Nat.fib (m + 5) = Nat.fib (m + 3) + Nat.fib (m + 4) := Nat.fib_add_two
  have hF3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
  have hpos : 0 < Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
  rw [show m + 3 + 2 = m + 5 by omega, hL, hF5, hF3]
  omega

/-- For every $d \in \mathbb{N}$, $L_d < F_{d+4}$. -/
private lemma lucas_lt_fib_add_four (d : ℕ) : lucas d < Nat.fib (d + 4) := by
  rcases lt_or_ge d 3 with hd | hd
  · interval_cases d <;> decide
  · exact (lucas_lt_fib_add_two hd).trans_le (Nat.fib_mono (by omega))

/-- For every $m \le n$, the Lucas product identity
$L_m L_n = L_{m+n} + (-1)^m L_{n-m}$ holds in $\mathbb{Z}$. -/
theorem lucas_mul_lucas_intCast {m n : ℕ} (hmn : m ≤ n) :
    (lucas m : ℤ) * (lucas n : ℤ) =
      (lucas (m + n) : ℤ) + (-1 : ℤ) ^ m * (lucas (n - m) : ℤ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_sub_cancel_left]
  suffices hR :
      (lucas m : ℝ) * (lucas (m + d) : ℝ) =
        (lucas (m + (m + d)) : ℝ) + (-1 : ℝ) ^ m * (lucas d : ℝ) by
    exact_mod_cast hR
  rw [coe_lucas_eq, coe_lucas_eq, coe_lucas_eq, coe_lucas_eq]
  have hprod : Real.goldenRatio ^ m * Real.goldenConj ^ m = (-1 : ℝ) ^ m := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  calc (Real.goldenRatio ^ m + Real.goldenConj ^ m) *
        (Real.goldenRatio ^ (m + d) + Real.goldenConj ^ (m + d))
      = (Real.goldenRatio ^ (m + (m + d)) + Real.goldenConj ^ (m + (m + d))) +
          (Real.goldenRatio ^ m * Real.goldenConj ^ m) *
            (Real.goldenRatio ^ d + Real.goldenConj ^ d) := by
        simp only [pow_add]
        ring
    _ = (Real.goldenRatio ^ (m + (m + d)) + Real.goldenConj ^ (m + (m + d))) +
          (-1 : ℝ) ^ m * (Real.goldenRatio ^ d + Real.goldenConj ^ d) := by
        rw [hprod]

/-- For every $m \le n$, the Fibonacci product identity
$5 F_m F_n = L_{m+n} - (-1)^m L_{n-m}$ holds in $\mathbb{Z}$. -/
theorem five_mul_fib_mul_fib_intCast {m n : ℕ} (hmn : m ≤ n) :
    5 * (Nat.fib m : ℤ) * (Nat.fib n : ℤ) =
      (lucas (m + n) : ℤ) - (-1 : ℤ) ^ m * (lucas (n - m) : ℤ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_sub_cancel_left]
  suffices hR :
      5 * (Nat.fib m : ℝ) * (Nat.fib (m + d) : ℝ) =
        (lucas (m + (m + d)) : ℝ) - (-1 : ℝ) ^ m * (lucas d : ℝ) by
    exact_mod_cast hR
  rw [Real.coe_fib_eq, Real.coe_fib_eq, coe_lucas_eq, coe_lucas_eq]
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5ne : Real.sqrt 5 ≠ 0 := by positivity
  have hprod : Real.goldenRatio ^ m * Real.goldenConj ^ m = (-1 : ℝ) ^ m := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  have hdiv :
      5 * ((Real.goldenRatio ^ m - Real.goldenConj ^ m) / Real.sqrt 5) *
        ((Real.goldenRatio ^ (m + d) - Real.goldenConj ^ (m + d)) / Real.sqrt 5) =
      (Real.goldenRatio ^ m - Real.goldenConj ^ m) *
        (Real.goldenRatio ^ (m + d) - Real.goldenConj ^ (m + d)) := by
    field_simp [h5ne]
    rw [hsq5]
    ring
  rw [hdiv]
  calc (Real.goldenRatio ^ m - Real.goldenConj ^ m) *
        (Real.goldenRatio ^ (m + d) - Real.goldenConj ^ (m + d))
      = (Real.goldenRatio ^ (m + (m + d)) + Real.goldenConj ^ (m + (m + d))) -
          (Real.goldenRatio ^ m * Real.goldenConj ^ m) *
            (Real.goldenRatio ^ d + Real.goldenConj ^ d) := by
        simp only [pow_add]
        ring
    _ = (Real.goldenRatio ^ (m + (m + d)) + Real.goldenConj ^ (m + (m + d))) -
          (-1 : ℝ) ^ m * (Real.goldenRatio ^ d + Real.goldenConj ^ d) := by
        rw [hprod]

/-- Concrete sandwich $F_6 < L_2^2 < F_7$ (i.e., $8 < 9 < 13$). -/
theorem fib_six_lt_lucas_two_sq_lt_fib_seven :
    Nat.fib 6 < lucas 2 * lucas 2 ∧ lucas 2 * lucas 2 < Nat.fib 7 := by
  decide

/-- Concrete solution identity $L_2 L_4 = F_8 = 21$. -/
theorem lucas_two_mul_lucas_four_eq_fib_eight :
    lucas 2 * lucas 4 = Nat.fib 8 ∧ Nat.fib 8 = 21 := by
  decide

/-- Concrete solution identity $F_3 F_3 = L_3 = 4$. -/
theorem fib_three_mul_fib_three_eq_lucas_three :
    Nat.fib 3 * Nat.fib 3 = lucas 3 ∧ lucas 3 = 4 := by
  decide

/-- Lower sandwich bound for Lucas products: for $2 \le m \le n$,
$F_{m+n+1} < L_m L_n$. -/
theorem fib_add_succ_lt_lucas_mul_lucas {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    Nat.fib (m + n + 1) < lucas m * lucas n := by
  have hid := lucas_mul_lucas_intCast hmn
  have hL : lucas (m + n) = Nat.fib (m + n - 1) + Nat.fib (m + n + 1) := by
    have h := lucas_succ_eq_fib_add_fib (m + n - 1)
    rwa [show m + n - 1 + 1 = m + n by omega, show m + n - 1 + 2 = m + n + 1 by omega] at h
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hsign : (-1 : ℤ) ^ m = 1 := by
      rw [hk, ← two_mul, pow_mul]
      norm_num
    have hpos1 : 0 < lucas (n - m) := lucas_pos (n - m)
    rw [hsign, one_mul, hL] at hid
    omega
  · have hsign : (-1 : ℤ) ^ m = -1 := by
      rw [hk, pow_add, pow_mul]
      norm_num
    have hm3 : 3 ≤ m := by omega
    have hlt : lucas (n - m) < Nat.fib (m + n - 1) :=
      (lucas_lt_fib_add_four (n - m)).trans_le (Nat.fib_mono (by omega))
    rw [hsign, neg_one_mul, hL] at hid
    omega

/-- Upper sandwich bound for Lucas products: for $2 \le m \le n$ with $(m, n) \ne (2, 2)$ and
$(m, n) \ne (2, 4)$, $L_m L_n < F_{m+n+2}$. -/
theorem lucas_mul_lucas_lt_fib_add_two {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (h22 : ¬(m = 2 ∧ n = 2)) (h24 : ¬(m = 2 ∧ n = 4)) :
    lucas m * lucas n < Nat.fib (m + n + 2) := by
  have hid := lucas_mul_lucas_intCast hmn
  have hL : lucas (m + n) = Nat.fib (m + n - 1) + Nat.fib (m + n + 1) := by
    have h := lucas_succ_eq_fib_add_fib (m + n - 1)
    rwa [show m + n - 1 + 1 = m + n by omega, show m + n - 1 + 2 = m + n + 1 by omega] at h
  have hF2 : Nat.fib (m + n + 2) = Nat.fib (m + n) + Nat.fib (m + n + 1) := Nat.fib_add_two
  have hF0 : Nat.fib (m + n) = Nat.fib (m + n - 2) + Nat.fib (m + n - 1) := by
    have h := Nat.fib_add_two (n := m + n - 2)
    rwa [show m + n - 2 + 2 = m + n by omega, show m + n - 2 + 1 = m + n - 1 by omega] at h
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hsign : (-1 : ℤ) ^ m = 1 := by
      rw [hk, ← two_mul, pow_mul]
      norm_num
    rw [hsign, one_mul] at hid
    have hlt : lucas (n - m) < Nat.fib (m + n - 2) := by
      by_cases hm4 : 4 ≤ m
      · exact (lucas_lt_fib_add_four (n - m)).trans_le (Nat.fib_mono (by omega))
      · have hm2 : m = 2 := by omega
        subst hm2
        set d := n - 2
        have hmn2 : 2 + n - 2 = d + 2 := by omega
        rw [hmn2]
        rcases lt_or_ge d 3 with hd | hd
        · interval_cases d
          · exfalso; exact h22 ⟨rfl, by omega⟩
          · decide
          · exfalso; exact h24 ⟨rfl, by omega⟩
        · exact lucas_lt_fib_add_two hd
    omega
  · have hsign : (-1 : ℤ) ^ m = -1 := by
      rw [hk, pow_add, pow_mul]
      norm_num
    have hpos : 0 < lucas (n - m) := lucas_pos (n - m)
    rw [hsign, neg_one_mul] at hid
    omega

private lemma lucas_add_five_eq (r : ℕ) :
    lucas (r + 5) = 5 * lucas (r + 1) + 3 * lucas r := by
  have h2 : lucas (r + 2) = lucas r + lucas (r + 1) := lucas_add_two r
  have h3 : lucas (r + 3) = lucas (r + 1) + lucas (r + 2) := lucas_add_two (r + 1)
  have h4 : lucas (r + 4) = lucas (r + 2) + lucas (r + 3) := lucas_add_two (r + 2)
  have h5 : lucas (r + 5) = lucas (r + 3) + lucas (r + 4) := lucas_add_two (r + 3)
  omega

private lemma five_mul_lucas_add_two_eq (r : ℕ) :
    5 * lucas (r + 2) = lucas (r + 5) + 2 * lucas r := by
  have h2 : lucas (r + 2) = lucas r + lucas (r + 1) := lucas_add_two r
  have h5 := lucas_add_five_eq r
  omega

/-- Lower sandwich bound for Fibonacci products: for $3 \le m \le n$ with $(m, n) \ne (3, 3)$,
$L_{m+n-4} < F_m F_n$. -/
theorem lucas_add_sub_four_lt_fib_mul_fib {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (h33 : ¬(m = 3 ∧ n = 3)) :
    lucas (m + n - 4) < Nat.fib m * Nat.fib n := by
  have hid := five_mul_fib_mul_fib_intCast hmn
  rw [mul_assoc, ← Int.natCast_mul] at hid
  have hsum : 7 ≤ m + n := by omega
  have h5 : lucas (m + n) = 5 * lucas (m + n - 4) + 3 * lucas (m + n - 5) := by
    have h := lucas_add_five_eq (m + n - 5)
    rwa [show m + n - 5 + 5 = m + n by omega, show m + n - 5 + 1 = m + n - 4 by omega] at h
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hsign : (-1 : ℤ) ^ m = 1 := by
      rw [hk, ← two_mul, pow_mul]
      norm_num
    rw [hsign, one_mul, h5] at hid
    have hm4 : 4 ≤ m := by omega
    have hlt : lucas (n - m) < 3 * lucas (m + n - 5) := by
      rcases eq_or_ne (n - m) 0 with hd0 | hd0
      · rw [hd0, lucas_zero]
        have hge : lucas 3 ≤ lucas (m + n - 5) := lucas_le_lucas (by omega) (by omega)
        have hl3 : lucas 3 = 4 := by decide
        omega
      · have hle : lucas (n - m) ≤ lucas (m + n - 5) := lucas_le_lucas (by omega) (by omega)
        have hpos : 0 < lucas (m + n - 5) := lucas_pos _
        omega
    omega
  · have hsign : (-1 : ℤ) ^ m = -1 := by
      rw [hk, pow_add, pow_mul]
      norm_num
    rw [hsign, neg_one_mul, h5] at hid
    have hpos : 0 < lucas (m + n - 5) := lucas_pos _
    omega

/-- Upper sandwich bound for Fibonacci products: for $3 \le m \le n$ with $(m, n) \ne (3, 3)$,
$F_m F_n < L_{m+n-3}$. -/
theorem fib_mul_fib_lt_lucas_add_sub_three {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (h33 : ¬(m = 3 ∧ n = 3)) :
    Nat.fib m * Nat.fib n < lucas (m + n - 3) := by
  have hid := five_mul_fib_mul_fib_intCast hmn
  rw [mul_assoc, ← Int.natCast_mul] at hid
  have hsum : 7 ≤ m + n := by omega
  have h5 : 5 * lucas (m + n - 3) = lucas (m + n) + 2 * lucas (m + n - 5) := by
    have h := five_mul_lucas_add_two_eq (m + n - 5)
    rwa [show m + n - 5 + 2 = m + n - 3 by omega, show m + n - 5 + 5 = m + n by omega] at h
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hsign : (-1 : ℤ) ^ m = 1 := by
      rw [hk, ← two_mul, pow_mul]
      norm_num
    rw [hsign, one_mul] at hid
    have hpos : 0 < lucas (m + n - 5) := lucas_pos _
    omega
  · have hsign : (-1 : ℤ) ^ m = -1 := by
      rw [hk, pow_add, pow_mul]
      norm_num
    rw [hsign, neg_one_mul] at hid
    have hlt : lucas (n - m) < 2 * lucas (m + n - 5) := by
      rcases eq_or_ne (n - m) 0 with hd0 | hd0
      · have hm5 : 5 ≤ m := by omega
        rw [hd0, lucas_zero]
        have hge : lucas 5 ≤ lucas (m + n - 5) := lucas_le_lucas (by omega) (by omega)
        have hl5 : lucas 5 = 11 := by decide
        omega
      · have hle : lucas (n - m) ≤ lucas (m + n - 5) := lucas_le_lucas (by omega) (by omega)
        have hpos : 0 < lucas (m + n - 5) := lucas_pos _
        omega
    omega

end Papers.arxiv_2312_02577
