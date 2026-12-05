module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Bašić, Lejla Smajlović, Zenan Šabanac,
   "Discrete Bessel functions and discrete wave equation", arXiv:2306.14656v1,
   https://arxiv.org/abs/2306.14656v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_14656.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Trigonometric Integral Representations of Discrete Bessel Functions

Trigonometric integral representations on $[0, \pi]$ for the forward and backward discrete Bessel
functions in *Discrete Bessel functions and discrete wave equation* (`arXiv:2306.14656` by Amar
Bašić, Lejla Smajlović, and Zenan Šabanac):

1. `discreteJ_eq_integral`:
   $$J_n^c(t) = \frac{i^n}{\pi} \int_0^\pi \cos(n\varphi)(1 - ic\cos\varphi)^t \, d\varphi$$
   for all $n \in \mathbb{N}_0$, $c \in \mathbb{C}$, and $t \in \mathbb{N}_0$.
2. `backDiscreteI_eq_integral`:
   $$\overline{I}_n^c(t) = \frac{1}{\pi} \int_0^\pi \cos(n\theta)(1 - c\cos\theta)^{-t}
     \, d\theta$$
   for all $n \in \mathbb{N}_0$, $c \in \mathbb{R}$ with $|c| < 1$, and $t \in \mathbb{N}_0$.
3. `backDiscreteJ_eq_integral`:
   $$\overline{J}_n^c(t) = \frac{(-i)^n}{\pi} \int_0^\pi \cos(n\theta)(1 - ic\cos\theta)^{-t}
     \, d\theta$$
   for all $n \in \mathbb{N}_0$, $c \in \mathbb{R}$, and $t \in \mathbb{N}_0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_14656

open Complex Filter Finset MeasureTheory Polynomial Set Topology
open scoped Interval Nat Real

section IntegralRepresentations

private lemma ofReal_ascPochhammer_eval_ir (k : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ k).eval x : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (x : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_right, ih]

private lemma ascPochhammer_eval_add_nat_ir (n m : ℕ) (x : ℂ) :
    (ascPochhammer ℂ (n + m)).eval x =
      (ascPochhammer ℂ n).eval x * (ascPochhammer ℂ m).eval (x + n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, ascPochhammer_succ_eval (n + m), ascPochhammer_succ_eval m, ih]
    push_cast
    ring

private lemma ascPochhammer_duplication_ir (k : ℕ) (x : ℂ) :
    (2 : ℂ) ^ (2 * k) * ((ascPochhammer ℂ k).eval x * (ascPochhammer ℂ k).eval (x + 1 / 2)) =
      (ascPochhammer ℂ (2 * k)).eval (2 * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, ascPochhammer_succ_eval (2 * k + 1),
      ascPochhammer_succ_eval (2 * k), ascPochhammer_succ_eval k x,
      ascPochhammer_succ_eval k (x + 1 / 2),
      show (2 : ℂ) ^ (2 * k + 1 + 1) = (2 : ℂ) ^ (2 * k) * 4 by rw [pow_succ, pow_succ]; ring]
    push_cast
    linear_combination (4 * (x + (k : ℂ)) * (x + 1 / 2 + (k : ℂ))) * ih

private lemma discreteJ_eq_zero_of_lt_ir {n t : ℕ} (c : ℂ) (htn : t < n) :
    discreteJ n c t = 0 := by
  rw [discreteJ_of_nonneg n c (Int.natCast_nonneg t), Int.cast_natCast,
    ascPochhammer_eval_neg_natCast_of_lt htn]
  simp

private lemma discreteJ_eq_sum_ir {n t : ℕ} (c : ℂ) (hnt : n ≤ t) :
    discreteJ n c (t : ℤ) =
      ∑ k ∈ range ((t - n) / 2 + 1),
        ((-1 : ℂ) ^ k * (t ! : ℂ) /
          ((k ! : ℂ) * ((t - 2 * k - n)! : ℂ) * ((n + k)! : ℂ))) * (c / 2) ^ (2 * k + n) := by
  rw [discreteJ_of_nonneg n c (Int.natCast_nonneg t)]
  set ℓ : ℕ := (t - n) / 2
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := range (ℓ + 1)),
    mul_sum]
  · refine sum_congr rfl fun k hk ↦ ?_
    have hkℓ : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2kn : n + 2 * k ≤ t := by omega
    have hsub : t - (n + 2 * k) = t - 2 * k - n := by omega
    simp only [smul_eq_mul, Int.cast_natCast]
    have hdup := ascPochhammer_duplication_ir k (((n : ℂ) - (t : ℂ)) / 2)
    rw [show 2 * (((n : ℂ) - (t : ℂ)) / 2) = -(t : ℂ) + (n : ℕ) by ring] at hdup
    have hpoch_eval : (ascPochhammer ℂ (n + 2 * k)).eval (-(t : ℂ)) =
        (-1 : ℂ) ^ (n + 2 * k) * ((t ! : ℂ) / ((t - 2 * k - n)! : ℂ)) := by
      rw [ascPochhammer_eval_neg_eq_descPochhammer ℂ (t : ℂ) (n + 2 * k),
        descPochhammer_eval_eq_descFactorial ℂ]
      have h1 : t.descFactorial (n + 2 * k) * (t - 2 * k - n)! = t ! := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm ((n + 2 * k)!), ← hsub,
          Nat.choose_mul_factorial_mul_factorial h2kn]
      have hfac : ((t.descFactorial (n + 2 * k) : ℕ) : ℂ) * ((t - 2 * k - n)! : ℂ) = (t ! : ℂ) := by
        exact_mod_cast h1
      have hsub_ne : ((t - 2 * k - n)! : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (t - 2 * k - n).factorial_ne_zero
      rw [eq_div_of_mul_eq hsub_ne hfac]
    have hdenom : (n ! : ℂ) * (ascPochhammer ℂ k).eval ((n : ℂ) + 1) = ((n + k)! : ℂ) := by
      have hnat : n ! * (ascPochhammer ℕ k).eval (n + 1) = (n + k)! := by
        rw [ascPochhammer_nat_eq_ascFactorial, ← Nat.factorial_mul_ascFactorial]
      exact_mod_cast hnat
    have h2pow : (2 : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hsub_ne : ((t - 2 * k - n)! : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (t - 2 * k - n).factorial_ne_zero
    have hnk_ne : ((n + k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n + k).factorial_ne_zero
    have hpoch_prod : (ascPochhammer ℂ n).eval (-(t : ℂ)) *
        ((ascPochhammer ℂ k).eval (((n : ℂ) - (t : ℂ)) / 2) *
          (ascPochhammer ℂ k).eval (((n : ℂ) - (t : ℂ)) / 2 + 1 / 2)) =
        (-1 : ℂ) ^ (n + 2 * k) * ((t ! : ℂ) / ((t - 2 * k - n)! : ℂ)) /
          (2 : ℂ) ^ (2 * k) := by
      rw [eq_div_iff h2pow]
      calc (ascPochhammer ℂ n).eval (-(t : ℂ)) *
            ((ascPochhammer ℂ k).eval (((n : ℂ) - (t : ℂ)) / 2) *
              (ascPochhammer ℂ k).eval (((n : ℂ) - (t : ℂ)) / 2 + 1 / 2)) * (2 : ℂ) ^ (2 * k)
          = (ascPochhammer ℂ n).eval (-(t : ℂ)) *
              ((2 : ℂ) ^ (2 * k) *
                ((ascPochhammer ℂ k).eval (((n : ℂ) - (t : ℂ)) / 2) *
                  (ascPochhammer ℂ k).eval (((n : ℂ) - (t : ℂ)) / 2 + 1 / 2))) := by ring
        _ = (ascPochhammer ℂ (n + 2 * k)).eval (-(t : ℂ)) := by
              rw [hdup, ← ascPochhammer_eval_add_nat_ir]
        _ = (-1 : ℂ) ^ (n + 2 * k) * ((t ! : ℂ) / ((t - 2 * k - n)! : ℂ)) := hpoch_eval
    have hc1 : (-c / 2) ^ n = (-1 : ℂ) ^ n * (c / 2) ^ n := by rw [← mul_pow]; congr 1; ring
    have hc2 : (-c ^ 2) ^ k = (-1 : ℂ) ^ k * c ^ (2 * k) := by
      rw [pow_mul, ← mul_pow]; congr 1; ring
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n + 2 * k) = 1 := by
      rw [← pow_add, show n + (n + 2 * k) = 2 * (n + k) by omega, pow_mul]; norm_num
    have hmul : (c / 2) ^ (2 * k + n) * (2 : ℂ) ^ (2 * k) = (c / 2) ^ n * c ^ (2 * k) := by
      calc (c / 2) ^ (2 * k + n) * (2 : ℂ) ^ (2 * k)
          = (c / 2) ^ n * ((c / 2) ^ (2 * k) * (2 : ℂ) ^ (2 * k)) := by
              rw [add_comm (2 * k) n, pow_add]; ring
        _ = (c / 2) ^ n * c ^ (2 * k) := by rw [← mul_pow, div_mul_cancel₀ _ two_ne_zero]
    calc (-c / 2) ^ n * (ascPochhammer ℂ n).eval (-(t : ℂ)) / (n ! : ℂ) *
          ((k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (((n : ℂ) - (t : ℂ)) / 2) *
            (ascPochhammer ℂ k).eval (((n : ℂ) - (t : ℂ)) / 2 + 1 / 2) *
            ((ascPochhammer ℂ k).eval ((n : ℂ) + 1))⁻¹ * (-c ^ 2) ^ k)
        = (-c / 2) ^ n *
            ((-1 : ℂ) ^ (n + 2 * k) * ((t ! : ℂ) / ((t - 2 * k - n)! : ℂ)) /
              (2 : ℂ) ^ (2 * k)) *
            ((n + k)! : ℂ)⁻¹ * (k ! : ℂ)⁻¹ * (-c ^ 2) ^ k := by
              rw [← hpoch_prod, ← hdenom, mul_inv]; ring
      _ = ((-1 : ℂ) ^ k * (t ! : ℂ) /
            ((k ! : ℂ) * ((t - 2 * k - n)! : ℂ) * ((n + k)! : ℂ))) * (c / 2) ^ (2 * k + n) := by
          rw [hc1, hc2]; field_simp [hk_ne, hsub_ne, hnk_ne, h2pow]
          calc (-1 : ℂ) ^ n * (c / 2) ^ n * (-1 : ℂ) ^ (n + 2 * k) * (t ! : ℂ) * c ^ (2 * k)
              = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ (n + 2 * k)) * (t ! : ℂ) *
                  ((c / 2) ^ n * c ^ (2 * k)) := by ring
            _ = (t ! : ℂ) * (2 : ℂ) ^ (2 * k) * (c / 2) ^ (2 * k + n) := by
                  rw [hsign, one_mul, ← hmul]; ring
  · intro k hk
    have hℓk : ℓ < k := by rw [Finset.mem_range, not_lt] at hk; omega
    simp only [Int.cast_natCast]
    rcases Nat.even_or_odd (t - n) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have ht_eq : (t : ℂ) = ((n + 2 * m : ℕ) : ℂ) := congrArg Nat.cast (by omega)
      push_cast at ht_eq
      rw [show (((n : ℂ) - (t : ℂ)) / 2) = -(m : ℂ) by rw [ht_eq]; ring,
        ascPochhammer_eval_neg_natCast_of_lt (by omega)]; simp
    · have ht_eq : (t : ℂ) = ((n + (2 * m + 1) : ℕ) : ℂ) := congrArg Nat.cast (by omega)
      push_cast at ht_eq
      rw [show (((n : ℂ) - (t : ℂ)) / 2 + 1 / 2) = -(m : ℂ) by rw [ht_eq]; ring,
        ascPochhammer_eval_neg_natCast_of_lt (by omega)]; simp

private lemma integral_neg_pi_to_pi_of_even {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_even : ∀ ψ, f (-ψ) = f ψ) :
    ∫ ψ in (-Real.pi)..Real.pi, f ψ = 2 * ∫ ψ in (0 : ℝ)..Real.pi, f ψ := by
  have h1 : IntervalIntegrable f volume (-Real.pi) 0 := hf_cont.intervalIntegrable (-Real.pi) 0
  have h2 : IntervalIntegrable f volume 0 Real.pi := hf_cont.intervalIntegrable 0 Real.pi
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, two_mul]
  congr 1
  have hcomp : ∫ ψ in (0 : ℝ)..Real.pi, f (-ψ) = ∫ ψ in (-Real.pi)..0, f ψ := by
    simp
  rw [← hcomp]
  exact intervalIntegral.integral_congr fun ψ _ ↦ hf_even ψ

private lemma integral_cos_nat_mul_cos_pow (n m : ℕ) :
    (1 / (Real.pi : ℂ)) *
        ∫ ψ in (0 : ℝ)..Real.pi, (Real.cos ((n : ℝ) * ψ) : ℂ) * (Real.cos ψ : ℂ) ^ m =
      if n ≤ m ∧ (m - n) % 2 = 0 then
        (1 / 2 : ℂ) ^ m * ((m.choose ((m - n) / 2) : ℕ) : ℂ)
      else 0 := by
  let f : ℝ → ℂ := fun ψ ↦ (Real.cos ((n : ℝ) * ψ) : ℂ) * (Real.cos ψ : ℂ) ^ m
  have hf_cont : Continuous f := by fun_prop
  have hf_even : ∀ ψ, f (-ψ) = f ψ := fun ψ ↦ by simp [f]
  have heven := integral_neg_pi_to_pi_of_even hf_cont hf_even
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcos_exp : ∀ θ : ℝ,
      (Real.cos θ : ℂ) = (Complex.exp ((θ : ℂ) * I) + Complex.exp (-(θ : ℂ) * I)) / 2 := by
    intro θ
    rw [Complex.ofReal_cos, Complex.cos]
  have h_expand : ∀ ψ : ℝ,
      f ψ = (1 / 2 : ℂ) ^ (m + 1) * ∑ j ∈ range (m + 1), (m.choose j : ℂ) *
        (Complex.exp ((((n : ℤ) + 2 * (j : ℤ) - (m : ℤ) : ℤ) : ℂ) * (ψ : ℂ) * I) +
          Complex.exp (((-(n : ℤ) + 2 * (j : ℤ) - (m : ℤ) : ℤ) : ℂ) * (ψ : ℂ) * I)) := by
    intro ψ
    dsimp only [f]
    rw [hcos_exp ((n : ℝ) * ψ), hcos_exp ψ, div_pow, add_pow]
    have hpow2 : (2 : ℂ)⁻¹ * ((2 : ℂ) ^ m)⁻¹ = (1 / 2 : ℂ) ^ (m + 1) := by
      rw [one_div, inv_pow, ← mul_inv, ← pow_succ']
    calc ((Complex.exp (((((n : ℝ) * ψ) : ℝ) : ℂ) * I) +
            Complex.exp (-((((n : ℝ) * ψ) : ℝ) : ℂ) * I)) / 2) *
          ((∑ j ∈ range (m + 1), Complex.exp ((ψ : ℂ) * I) ^ j *
            Complex.exp (-(ψ : ℂ) * I) ^ (m - j) * (m.choose j : ℂ)) / (2 : ℂ) ^ m)
        = (2 : ℂ)⁻¹ * ((2 : ℂ) ^ m)⁻¹ *
            ((Complex.exp ((n : ℂ) * (ψ : ℂ) * I) + Complex.exp (-((n : ℂ) * (ψ : ℂ)) * I)) *
              ∑ j ∈ range (m + 1), Complex.exp ((ψ : ℂ) * I) ^ j *
                Complex.exp (-(ψ : ℂ) * I) ^ (m - j) * (m.choose j : ℂ)) := by
          simp only [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_natCast]
          ring
      _ = (1 / 2 : ℂ) ^ (m + 1) * ∑ j ∈ range (m + 1), (m.choose j : ℂ) *
            (Complex.exp ((((n : ℤ) + 2 * (j : ℤ) - (m : ℤ) : ℤ) : ℂ) * (ψ : ℂ) * I) +
              Complex.exp (((-(n : ℤ) + 2 * (j : ℤ) - (m : ℤ) : ℤ) : ℂ) * (ψ : ℂ) * I)) := by
          rw [hpow2, mul_sum]
          congr 1
          refine sum_congr rfl fun j hj ↦ ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub_cast : ((m - j : ℕ) : ℂ) = (m : ℂ) - (j : ℂ) := Nat.cast_sub hjm
          rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
          calc (Complex.exp ((n : ℂ) * (ψ : ℂ) * I) + Complex.exp (-((n : ℂ) * (ψ : ℂ)) * I)) *
                (Complex.exp ((j : ℂ) * ((ψ : ℂ) * I)) *
                  Complex.exp (((m - j : ℕ) : ℂ) * (-(ψ : ℂ) * I)) * (m.choose j : ℂ))
              = (m.choose j : ℂ) *
                  (Complex.exp ((n : ℂ) * (ψ : ℂ) * I) *
                      (Complex.exp ((j : ℂ) * ((ψ : ℂ) * I)) *
                        Complex.exp (((m - j : ℕ) : ℂ) * (-(ψ : ℂ) * I))) +
                    Complex.exp (-((n : ℂ) * (ψ : ℂ)) * I) *
                      (Complex.exp ((j : ℂ) * ((ψ : ℂ) * I)) *
                        Complex.exp (((m - j : ℕ) : ℂ) * (-(ψ : ℂ) * I)))) := by ring
            _ = (m.choose j : ℂ) *
                  (Complex.exp ((((n : ℤ) + 2 * (j : ℤ) - (m : ℤ) : ℤ) : ℂ) * (ψ : ℂ) * I) +
                    Complex.exp (((-(n : ℤ) + 2 * (j : ℤ) - (m : ℤ) : ℤ) : ℂ) * (ψ : ℂ) * I)) := by
                  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
                  push_cast
                  rw [hsub_cast]
                  congr 2 <;> congr 1 <;> ring
  have hint_eq : ∫ ψ in (-Real.pi)..Real.pi, f ψ =
      (1 / 2 : ℂ) ^ (m + 1) * ∑ j ∈ range (m + 1), (m.choose j : ℂ) *
        ((if (n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then 2 * (Real.pi : ℂ) else 0) +
          (if -(n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then 2 * (Real.pi : ℂ) else 0)) := by
    rw [intervalIntegral.integral_congr fun ψ _ ↦ h_expand ψ, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum]
    · congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
      · simp only [TauCeti.integral_cexp_intCast_mul_mul_I]
      · exact (by fun_prop : Continuous fun ψ : ℝ ↦
          Complex.exp ((((n : ℤ) + 2 * (j : ℤ) - (m : ℤ) : ℤ) : ℂ) *
            (ψ : ℂ) * I)).intervalIntegrable _ _
      · exact (by fun_prop : Continuous fun ψ : ℝ ↦
          Complex.exp (((-(n : ℤ) + 2 * (j : ℤ) - (m : ℤ) : ℤ) : ℂ) *
            (ψ : ℂ) * I)).intervalIntegrable _ _
    · intro j _
      exact (by fun_prop : Continuous fun ψ : ℝ ↦ (m.choose j : ℂ) *
        (Complex.exp ((((n : ℤ) + 2 * (j : ℤ) - (m : ℤ) : ℤ) : ℂ) * (ψ : ℂ) * I) +
          Complex.exp (((-(n : ℤ) + 2 * (j : ℤ) - (m : ℤ) : ℤ) : ℂ) *
            (ψ : ℂ) * I))).intervalIntegrable _ _
  have h_half_int : (1 / (Real.pi : ℂ)) * ∫ ψ in (0 : ℝ)..Real.pi, f ψ =
      (1 / 2 : ℂ) ^ (m + 1) * ∑ j ∈ range (m + 1), (m.choose j : ℂ) *
        ((if (n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then (1 : ℂ) else 0) +
          (if -(n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then (1 : ℂ) else 0)) := by
    have h2 : 2 * ((1 / (Real.pi : ℂ)) * ∫ ψ in (0 : ℝ)..Real.pi, f ψ) =
        2 * ((1 / 2 : ℂ) ^ (m + 1) * ∑ j ∈ range (m + 1), (m.choose j : ℂ) *
          ((if (n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then (1 : ℂ) else 0) +
            (if -(n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then (1 : ℂ) else 0))) := by
      calc 2 * ((1 / (Real.pi : ℂ)) * ∫ ψ in (0 : ℝ)..Real.pi, f ψ)
          = (1 / (Real.pi : ℂ)) * (2 * ∫ ψ in (0 : ℝ)..Real.pi, f ψ) := by ring
        _ = (1 / (Real.pi : ℂ)) * ∫ ψ in (-Real.pi)..Real.pi, f ψ := by rw [heven]
        _ = ((1 / (Real.pi : ℂ)) * (1 / 2 : ℂ) ^ (m + 1)) * ∑ j ∈ range (m + 1), (m.choose j : ℂ) *
              ((if (n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then 2 * (Real.pi : ℂ) else 0) +
                (if -(n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then 2 * (Real.pi : ℂ) else 0)) := by
              rw [hint_eq, mul_assoc]
        _ = ∑ j ∈ range (m + 1), ((1 / (Real.pi : ℂ)) * (1 / 2 : ℂ) ^ (m + 1)) *
              ((m.choose j : ℂ) *
                ((if (n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then 2 * (Real.pi : ℂ) else 0) +
                  (if -(n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then 2 * (Real.pi : ℂ) else 0))) := by
              rw [mul_sum]
        _ = ∑ j ∈ range (m + 1), (2 * (1 / 2 : ℂ) ^ (m + 1)) *
              ((m.choose j : ℂ) *
                ((if (n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then (1 : ℂ) else 0) +
                  (if -(n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then (1 : ℂ) else 0))) := by
              refine sum_congr rfl fun j _ ↦ ?_
              split_ifs <;> field_simp [hpi_ne] <;> ring
        _ = 2 * ((1 / 2 : ℂ) ^ (m + 1) * ∑ j ∈ range (m + 1), (m.choose j : ℂ) *
              ((if (n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then (1 : ℂ) else 0) +
                (if -(n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then (1 : ℂ) else 0))) := by
              rw [← mul_sum, mul_assoc]
    exact mul_left_cancel₀ two_ne_zero h2
  rw [h_half_int]
  split_ifs with hcond
  · rcases hcond with ⟨hnm, hpar⟩
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = n + 2 * k := ⟨(m - n) / 2, by omega⟩
    have hk_mem : k ∈ range (n + 2 * k + 1) := Finset.mem_range.mpr (by omega)
    have hnk_mem : n + k ∈ range (n + 2 * k + 1) := Finset.mem_range.mpr (by omega)
    have hsum1 : ∑ j ∈ range (n + 2 * k + 1), ((n + 2 * k).choose j : ℂ) *
        (if (n : ℤ) + 2 * (j : ℤ) - ((n + 2 * k : ℕ) : ℤ) = 0 then (1 : ℂ) else 0) =
        ((n + 2 * k).choose k : ℂ) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        have hne : (n : ℤ) + 2 * (j : ℤ) - ((n + 2 * k : ℕ) : ℤ) ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
      · intro hk; exact absurd hk_mem hk
    have hsum2 : ∑ j ∈ range (n + 2 * k + 1), ((n + 2 * k).choose j : ℂ) *
        (if -(n : ℤ) + 2 * (j : ℤ) - ((n + 2 * k : ℕ) : ℤ) = 0 then (1 : ℂ) else 0) =
        ((n + 2 * k).choose (n + k) : ℂ) := by
      rw [Finset.sum_eq_single (n + k)]
      · have heq : -(n : ℤ) + 2 * ((n + k : ℕ) : ℤ) - ((n + 2 * k : ℕ) : ℤ) = 0 := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, mul_one]
      · intro j _ hjk
        have hne : -(n : ℤ) + 2 * (j : ℤ) - ((n + 2 * k : ℕ) : ℤ) ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
      · intro hnk; exact absurd hnk_mem hnk
    have hchoose : (n + 2 * k).choose (n + k) = (n + 2 * k).choose k := by
      rw [← Nat.choose_symm (by omega : n + k ≤ n + 2 * k)]
      congr 1; omega
    have hsub : (n + 2 * k - n) / 2 = k := by omega
    rw [hsub, pow_succ, mul_assoc]
    congr 1
    have htot : ∑ j ∈ range (n + 2 * k + 1), ((n + 2 * k).choose j : ℂ) *
        ((if (n : ℤ) + 2 * (j : ℤ) - ((n + 2 * k : ℕ) : ℤ) = 0 then (1 : ℂ) else 0) +
          (if -(n : ℤ) + 2 * (j : ℤ) - ((n + 2 * k : ℕ) : ℤ) = 0 then (1 : ℂ) else 0)) =
        2 * ((n + 2 * k).choose k : ℂ) := by
      calc ∑ j ∈ range (n + 2 * k + 1), ((n + 2 * k).choose j : ℂ) *
              ((if (n : ℤ) + 2 * (j : ℤ) - ((n + 2 * k : ℕ) : ℤ) = 0 then (1 : ℂ) else 0) +
                (if -(n : ℤ) + 2 * (j : ℤ) - ((n + 2 * k : ℕ) : ℤ) = 0 then (1 : ℂ) else 0))
          = (∑ j ∈ range (n + 2 * k + 1), ((n + 2 * k).choose j : ℂ) *
              (if (n : ℤ) + 2 * (j : ℤ) - ((n + 2 * k : ℕ) : ℤ) = 0 then (1 : ℂ) else 0)) +
            (∑ j ∈ range (n + 2 * k + 1), ((n + 2 * k).choose j : ℂ) *
              (if -(n : ℤ) + 2 * (j : ℤ) - ((n + 2 * k : ℕ) : ℤ) = 0 then (1 : ℂ) else 0)) := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun j _ ↦ by ring
        _ = ((n + 2 * k).choose k : ℂ) + ((n + 2 * k).choose (n + k) : ℂ) := by
            rw [hsum1, hsum2]
        _ = 2 * ((n + 2 * k).choose k : ℂ) := by rw [hchoose]; ring
    rw [htot]
    ring
  · have hzero : ∑ j ∈ range (m + 1), (m.choose j : ℂ) *
        ((if (n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then (1 : ℂ) else 0) +
          (if -(n : ℤ) + 2 * (j : ℤ) - (m : ℤ) = 0 then (1 : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne1 : (n : ℤ) + 2 * (j : ℤ) - (m : ℤ) ≠ 0 := fun heq ↦ hcond ⟨by omega, by omega⟩
      have hne2 : -(n : ℤ) + 2 * (j : ℤ) - (m : ℤ) ≠ 0 := fun heq ↦ hcond ⟨by omega, by omega⟩
      simp [hne1, hne2]
    rw [hzero, mul_zero]

/-- Trigonometric integral representation of the forward discrete $J$-Bessel function:
$$J_n^c(t) = \frac{i^n}{\pi} \int_0^\pi \cos(n\varphi)(1 - ic\cos\varphi)^t \, d\varphi$$
for all $n \in \mathbb{N}_0$, $c \in \mathbb{C}$, and $t \in \mathbb{N}_0$. -/
theorem discreteJ_eq_integral (n : ℕ) (c : ℂ) (t : ℕ) :
    discreteJ n c t =
      (Complex.I ^ n / Real.pi) *
        ∫ ψ in (0 : ℝ)..Real.pi,
          (Real.cos ((n : ℝ) * ψ) : ℂ) * (1 - Complex.I * c * (Real.cos ψ : ℂ)) ^ t := by
  have hexp : ∀ ψ : ℝ,
      (Real.cos ((n : ℝ) * ψ) : ℂ) * (1 - Complex.I * c * (Real.cos ψ : ℂ)) ^ t =
        ∑ m ∈ range (t + 1), ((t.choose m : ℂ) * (-Complex.I * c) ^ m) *
          ((Real.cos ((n : ℝ) * ψ) : ℂ) * (Real.cos ψ : ℂ) ^ m) := by
    intro ψ
    rw [sub_eq_add_neg, add_comm (1 : ℂ), add_pow, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    have hpow : (-(Complex.I * c * (Real.cos ψ : ℂ))) ^ m =
        (-Complex.I * c) ^ m * (Real.cos ψ : ℂ) ^ m := by
      rw [← mul_pow]; congr 1; ring
    rw [one_pow, mul_one, hpow]
    ring
  have hrhs : (Complex.I ^ n / Real.pi) *
      ∫ ψ in (0 : ℝ)..Real.pi,
        (Real.cos ((n : ℝ) * ψ) : ℂ) * (1 - Complex.I * c * (Real.cos ψ : ℂ)) ^ t =
      ∑ m ∈ range (t + 1), Complex.I ^ n * ((t.choose m : ℂ) * (-Complex.I * c) ^ m *
        if n ≤ m ∧ (m - n) % 2 = 0 then
          (1 / 2 : ℂ) ^ m * ((m.choose ((m - n) / 2) : ℕ) : ℂ)
        else 0) := by
    rw [intervalIntegral.integral_congr fun ψ _ ↦ hexp ψ, intervalIntegral.integral_finsetSum]
    · rw [mul_sum]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, ← integral_cos_nat_mul_cos_pow n m]
      ring
    · intro m _
      exact (by fun_prop : Continuous fun ψ : ℝ ↦
        ((t.choose m : ℂ) * (-Complex.I * c) ^ m) *
          ((Real.cos ((n : ℝ) * ψ) : ℂ) * (Real.cos ψ : ℂ) ^ m)).intervalIntegrable _ _
  rw [hrhs]
  by_cases hnt : n ≤ t
  · rw [discreteJ_eq_sum_ir c hnt]
    have hfilt : ∑ m ∈ range (t + 1), Complex.I ^ n * ((t.choose m : ℂ) * (-Complex.I * c) ^ m *
          if n ≤ m ∧ (m - n) % 2 = 0 then
            (1 / 2 : ℂ) ^ m * ((m.choose ((m - n) / 2) : ℕ) : ℂ)
          else 0) =
        ∑ m ∈ (range (t + 1)).filter (fun m ↦ n ≤ m ∧ (m - n) % 2 = 0),
          Complex.I ^ n * ((t.choose m : ℂ) * (-Complex.I * c) ^ m *
            ((1 / 2 : ℂ) ^ m * ((m.choose ((m - n) / 2) : ℕ) : ℂ))) := by
      simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
    rw [hfilt]
    refine Finset.sum_bij (fun k _ ↦ n + 2 * k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      exact mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, by omega⟩⟩
    · intro k₁ _ k₂ _ heq; omega
    · intro m hm
      rcases mem_filter.mp hm with ⟨hm1, hnm, hpar⟩
      rw [Finset.mem_range] at hm1
      exact ⟨(m - n) / 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      have h2kn : n + 2 * k ≤ t := by rw [Finset.mem_range] at hk; omega
      have hsub_t : t - (n + 2 * k) = t - 2 * k - n := by omega
      have hsub_n : (n + 2 * k - n) / 2 = k := by omega
      rw [hsub_n]
      have hnat : (t.choose (n + 2 * k) * (n + 2 * k).choose k) *
          (k ! * (t - 2 * k - n)! * (n + k)!) = t ! := by
        calc (t.choose (n + 2 * k) * (n + 2 * k).choose k) *
              (k ! * (t - 2 * k - n)! * (n + k)!)
            = t.choose (n + 2 * k) *
                ((n + 2 * k).choose k * k ! * (n + k)!) * (t - (n + 2 * k))! := by
                rw [hsub_t]; ring
          _ = t.choose (n + 2 * k) * (n + 2 * k)! * (t - (n + 2 * k))! := by
                have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + 2 * k)
                rw [show n + 2 * k - k = n + k by omega] at h1
                rw [h1]
          _ = t ! := Nat.choose_mul_factorial_mul_factorial h2kn
      have hcast : ((t.choose (n + 2 * k) : ℂ) * ((n + 2 * k).choose k : ℂ)) *
          ((k ! : ℂ) * ((t - 2 * k - n)! : ℂ) * ((n + k)! : ℂ)) = (t ! : ℂ) := by
        exact_mod_cast hnat
      have hden_ne : ((k ! : ℂ) * ((t - 2 * k - n)! : ℂ) * ((n + k)! : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
          (Nat.cast_ne_zero.mpr (t - 2 * k - n).factorial_ne_zero))
          (Nat.cast_ne_zero.mpr (n + k).factorial_ne_zero)
      have hchoose : (t.choose (n + 2 * k) : ℂ) * ((n + 2 * k).choose k : ℂ) =
          (t ! : ℂ) / ((k ! : ℂ) * ((t - 2 * k - n)! : ℂ) * ((n + k)! : ℂ)) :=
        eq_div_of_mul_eq hden_ne hcast
      have hIc : Complex.I ^ n * (-Complex.I * c) ^ (n + 2 * k) * (1 / 2 : ℂ) ^ (n + 2 * k) =
          (-1 : ℂ) ^ k * (c / 2) ^ (2 * k + n) := by
        have h1 : (-Complex.I * c) ^ (n + 2 * k) =
            (-1 : ℂ) ^ (n + 2 * k) * Complex.I ^ (n + 2 * k) * c ^ (n + 2 * k) := by
          rw [show -Complex.I * c = (-1 : ℂ) * Complex.I * c by ring, mul_pow, mul_pow]
        have h2 : Complex.I ^ n * ((-1 : ℂ) ^ (n + 2 * k) * Complex.I ^ (n + 2 * k)) =
            (-1 : ℂ) ^ k := by
          calc Complex.I ^ n * ((-1 : ℂ) ^ (n + 2 * k) * Complex.I ^ (n + 2 * k))
              = (-1 : ℂ) ^ (n + 2 * k) * (Complex.I ^ n * Complex.I ^ (n + 2 * k)) := by ring
            _ = (-1 : ℂ) ^ (n + 2 * k) * Complex.I ^ (2 * (n + k)) := by
                  rw [← pow_add, show n + (n + 2 * k) = 2 * (n + k) by omega]
            _ = (-1 : ℂ) ^ (n + 2 * k) * (-1 : ℂ) ^ (n + k) := by rw [pow_mul, Complex.I_sq]
            _ = (-1 : ℂ) ^ (2 * (n + k) + k) := by
                  rw [← pow_add, show n + 2 * k + (n + k) = 2 * (n + k) + k by omega]
            _ = (-1 : ℂ) ^ k := by rw [pow_add, pow_mul]; norm_num
        calc Complex.I ^ n * (-Complex.I * c) ^ (n + 2 * k) * (1 / 2 : ℂ) ^ (n + 2 * k)
            = (Complex.I ^ n * ((-1 : ℂ) ^ (n + 2 * k) * Complex.I ^ (n + 2 * k))) *
                (c * (1 / 2 : ℂ)) ^ (n + 2 * k) := by
              rw [h1, mul_pow]; ring
          _ = (-1 : ℂ) ^ k * (c / 2) ^ (2 * k + n) := by
              rw [h2, add_comm n (2 * k)]; congr 2; ring
      calc ((-1 : ℂ) ^ k * (t ! : ℂ) /
              ((k ! : ℂ) * ((t - 2 * k - n)! : ℂ) * ((n + k)! : ℂ))) * (c / 2) ^ (2 * k + n)
          = ((t.choose (n + 2 * k) : ℂ) * ((n + 2 * k).choose k : ℂ)) *
              (Complex.I ^ n * (-Complex.I * c) ^ (n + 2 * k) * (1 / 2 : ℂ) ^ (n + 2 * k)) := by
              rw [hchoose, hIc]; ring
        _ = Complex.I ^ n * ((t.choose (n + 2 * k) : ℂ) * (-Complex.I * c) ^ (n + 2 * k) *
              ((1 / 2 : ℂ) ^ (n + 2 * k) * ((n + 2 * k).choose k : ℂ))) := by ring
  · rw [discreteJ_eq_zero_of_lt_ir c (by omega)]
    symm
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmt : m ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hne : ¬ (n ≤ m ∧ (m - n) % 2 = 0) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero, mul_zero]

private lemma backDiscreteI_eq_integral_of_norm_lt_one (n : ℕ) {w : ℂ} (hw : ‖w‖ < 1) (t : ℕ) :
    backDiscreteI n w t =
      (1 / (Real.pi : ℂ)) *
        ∫ ψ in (0 : ℝ)..Real.pi,
          (Real.cos ((n : ℝ) * ψ) : ℂ) * (1 - w * (Real.cos ψ : ℂ)) ^ (-(t : ℤ)) := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rcases eq_or_ne t 0 with rfl | ht0
  · have hlhs : backDiscreteI n w (0 : ℕ) = if n = 0 then 1 else 0 := by
      rcases n with _ | n
      · have hw2 : ‖w ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg w]
        simp only [backDiscreteI_def, Nat.cast_zero, Int.cast_zero, pow_zero,
          ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, mul_one, ite_true]
        rw [hypergeomHalfShift_eq_ordinaryHypergeometric 0 0 hw2]
        simp only [Nat.cast_zero, Int.cast_zero, add_zero, zero_div, zero_add, Nat.cast_one,
          div_one, one_mul]
        rw [← (hasSum_ordinaryHypergeometric (0 : ℂ) (1 / 2 : ℂ) (1 : ℂ) hw2).tsum_eq,
          tsum_eq_single 0]
        · simp [ordinaryHypergeometricCoefficient]
        · intro m hm
          simp [ordinaryHypergeometricCoefficient, Nat.pos_of_ne_zero hm]
      · simp [backDiscreteI_def, ascPochhammer_succ_left]
    have hrhs : ∫ ψ in (0 : ℝ)..Real.pi,
        (Real.cos ((n : ℝ) * ψ) : ℂ) * (1 - w * (Real.cos ψ : ℂ)) ^ (-((0 : ℕ) : ℤ)) =
        if n = 0 then (Real.pi : ℂ) else 0 := by
      simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]
      rw [intervalIntegral.integral_ofReal]
      have hint := TauCeti.integral_cos_int_mul (n : ℤ)
      simp only [Int.cast_natCast] at hint
      rw [hint]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · simp [hn0]
    rw [hlhs, hrhs]
    split_ifs <;> simp [hpi_ne]
  · have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
    let F : ℕ → ℝ → ℂ := fun m ψ ↦
      (Real.cos ((n : ℝ) * ψ) : ℂ) *
        ((ascPochhammer ℂ m).eval (t : ℂ) / (m ! : ℂ) * (w * (Real.cos ψ : ℂ)) ^ m)
    let bound : ℕ → ℝ → ℝ := fun m _ ↦
      (ascPochhammer ℝ m).eval (t : ℝ) / (m ! : ℝ) * ‖w‖ ^ m
    have hbound_nonneg : ∀ m : ℕ, 0 ≤ (ascPochhammer ℝ m).eval (t : ℝ) / (m ! : ℝ) := fun m ↦
      div_nonneg (ascPochhammer_pos m _ ht_pos).le (Nat.cast_nonneg _)
    have hbound_sum :
        Summable fun m : ℕ ↦ (ascPochhammer ℝ m).eval (t : ℝ) / (m ! : ℝ) * ‖w‖ ^ m := by
      have hw_norm : ‖(‖w‖ : ℂ)‖ < 1 := by simpa using hw
      have hcsum := (Complex.hasSum_one_sub_cpow_neg (t : ℂ) hw_norm).summable.norm
      refine hcsum.congr fun m ↦ ?_
      rw [← Complex.ofReal_natCast t, ← ofReal_ascPochhammer_eval_ir,
        ← Complex.ofReal_natCast (m !), ← Complex.ofReal_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hbound_nonneg m), norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg w)]
    have hhasSum : HasSum (fun m : ℕ ↦ ∫ ψ in (0 : ℝ)..Real.pi, F m ψ)
        (∫ ψ in (0 : ℝ)..Real.pi,
          (Real.cos ((n : ℝ) * ψ) : ℂ) * (1 - w * (Real.cos ψ : ℂ)) ^ (-(t : ℤ))) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence bound
        (fun m ↦ (by fun_prop : Continuous (F m)).aestronglyMeasurable)
        (fun m ↦ Filter.Eventually.of_forall fun ψ _ ↦ ?_)
        (Filter.Eventually.of_forall fun _ _ ↦ hbound_sum)
        (intervalIntegrable_const
          (c := ∑' m : ℕ, (ascPochhammer ℝ m).eval (t : ℝ) / (m ! : ℝ) * ‖w‖ ^ m))
        (Filter.Eventually.of_forall fun ψ _ ↦ ?_)
      · dsimp only [F, bound]
        rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
          ← Complex.ofReal_natCast t, ← ofReal_ascPochhammer_eval_ir,
          ← Complex.ofReal_natCast (m !), ← Complex.ofReal_div, Complex.norm_real,
          Real.norm_of_nonneg (hbound_nonneg m)]
        have hcos1 : |Real.cos ((n : ℝ) * ψ)| ≤ 1 := Real.abs_cos_le_one _
        have hcos2 : |Real.cos ψ| ≤ 1 := Real.abs_cos_le_one _
        have hpow_le : (‖w‖ * |Real.cos ψ|) ^ m ≤ ‖w‖ ^ m :=
          pow_le_pow_left₀ (mul_nonneg (norm_nonneg w) (abs_nonneg _))
            (mul_le_of_le_one_right (norm_nonneg w) hcos2) m
        have hnonneg2 : 0 ≤ (ascPochhammer ℝ m).eval (t : ℝ) / (m ! : ℝ) *
            (‖w‖ * |Real.cos ψ|) ^ m :=
          mul_nonneg (hbound_nonneg m) (pow_nonneg (mul_nonneg (norm_nonneg w) (abs_nonneg _)) m)
        calc |Real.cos ((n : ℝ) * ψ)| *
              ((ascPochhammer ℝ m).eval (t : ℝ) / (m ! : ℝ) * (‖w‖ * |Real.cos ψ|) ^ m)
            ≤ 1 * ((ascPochhammer ℝ m).eval (t : ℝ) / (m ! : ℝ) * ‖w‖ ^ m) :=
              mul_le_mul hcos1
                (mul_le_mul_of_nonneg_left hpow_le (hbound_nonneg m)) hnonneg2 zero_le_one
          _ = (ascPochhammer ℝ m).eval (t : ℝ) / (m ! : ℝ) * ‖w‖ ^ m := one_mul _
      · have hwψ : ‖w * (Real.cos ψ : ℂ)‖ < 1 := by
          rw [norm_mul, Complex.norm_real]
          exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg w) (Real.abs_cos_le_one ψ)) hw
        have hpt := (Complex.hasSum_one_sub_cpow_neg (t : ℂ) hwψ).mul_left
          (Real.cos ((n : ℝ) * ψ) : ℂ)
        rw [← Complex.cpow_intCast, Int.cast_neg, Int.cast_natCast]
        exact hpt
    have hterm_int : ∀ m : ℕ,
        (1 / (Real.pi : ℂ)) * ∫ ψ in (0 : ℝ)..Real.pi, F m ψ =
          if n ≤ m ∧ (m - n) % 2 = 0 then
            ((ascPochhammer ℂ m).eval (t : ℂ) / (m ! : ℂ)) * w ^ m *
              ((1 / 2 : ℂ) ^ m * ((m.choose ((m - n) / 2) : ℕ) : ℂ))
          else 0 := by
      intro m
      have hF_rw : ∀ ψ : ℝ, F m ψ =
          ((ascPochhammer ℂ m).eval (t : ℂ) / (m ! : ℂ) * w ^ m) *
            ((Real.cos ((n : ℝ) * ψ) : ℂ) * (Real.cos ψ : ℂ) ^ m) := fun ψ ↦ by
        dsimp only [F]; rw [mul_pow]; ring
      rw [intervalIntegral.integral_congr fun ψ _ ↦ hF_rw ψ, intervalIntegral.integral_const_mul,
        ← mul_assoc, mul_comm (1 / (Real.pi : ℂ)), mul_assoc, integral_cos_nat_mul_cos_pow n m]
      split_ifs <;> ring
    have hpref_sum : HasSum
        (fun k : ℕ ↦ ((w / 2) ^ n * (ascPochhammer ℂ n).eval (t : ℂ) / (n ! : ℂ)) *
          (ordinaryHypergeometricCoefficient (((n : ℂ) + (t : ℂ)) / 2)
            (((n : ℂ) + (t : ℂ)) / 2 + 1 / 2) ((n : ℂ) + 1) k * (w ^ 2) ^ k))
        (backDiscreteI n w t) := by
      have hw2 : ‖w ^ 2‖ < 1 := by
        rw [norm_pow]
        nlinarith [norm_nonneg w]
      have hgeom := (hasSum_ordinaryHypergeometric
        (((n : ℂ) + (t : ℂ)) / 2) (((n : ℂ) + (t : ℂ)) / 2 + 1 / 2) ((n : ℂ) + 1) hw2).mul_left
        ((w / 2) ^ n * (ascPochhammer ℂ n).eval (t : ℂ) / (n ! : ℂ))
      have hhyp := hypergeomHalfShift_eq_ordinaryHypergeometric n (t : ℤ) hw2
      simp only [Int.cast_natCast] at hhyp
      rw [← hhyp] at hgeom
      simpa [backDiscreteI_def, smul_eq_mul] using hgeom
    have hterm_eq : ∀ k : ℕ,
        ((w / 2) ^ n * (ascPochhammer ℂ n).eval (t : ℂ) / (n ! : ℂ)) *
          (ordinaryHypergeometricCoefficient (((n : ℂ) + (t : ℂ)) / 2)
            (((n : ℂ) + (t : ℂ)) / 2 + 1 / 2) ((n : ℂ) + 1) k * (w ^ 2) ^ k) =
        (1 / (Real.pi : ℂ)) * ∫ ψ in (0 : ℝ)..Real.pi, F (n + 2 * k) ψ := by
      intro k
      rw [hterm_int (n + 2 * k), ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h,
        show (n + 2 * k - n) / 2 = k by omega]
      have hdup := ascPochhammer_duplication_ir k (((n : ℂ) + (t : ℂ)) / 2)
      rw [show 2 * (((n : ℂ) + (t : ℂ)) / 2) = (t : ℂ) + (n : ℕ) by ring] at hdup
      have hpoch_add : (ascPochhammer ℂ (n + 2 * k)).eval (t : ℂ) =
          (ascPochhammer ℂ n).eval (t : ℂ) *
            ((2 : ℂ) ^ (2 * k) *
              ((ascPochhammer ℂ k).eval (((n : ℂ) + (t : ℂ)) / 2) *
                (ascPochhammer ℂ k).eval (((n : ℂ) + (t : ℂ)) / 2 + 1 / 2))) := by
        rw [hdup, ← ascPochhammer_eval_add_nat_ir]
      have hdenom : (n ! : ℂ) * (ascPochhammer ℂ k).eval ((n : ℂ) + 1) = ((n + k)! : ℂ) := by
        have hnat : n ! * (ascPochhammer ℕ k).eval (n + 1) = (n + k)! := by
          rw [ascPochhammer_nat_eq_ascFactorial, ← Nat.factorial_mul_ascFactorial]
        exact_mod_cast hnat
      have hchoose_fac : (((n + 2 * k).choose k : ℕ) : ℂ) / ((n + 2 * k)! : ℂ) =
          1 / ((k ! : ℂ) * ((n + k)! : ℂ)) := by
        have hnat : (n + 2 * k).choose k * (k ! * (n + k)!) = (n + 2 * k)! := by
          have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + 2 * k)
          rw [show n + 2 * k - k = n + k by omega] at h1
          linarith
        have hcast : (((n + 2 * k).choose k : ℕ) : ℂ) * ((k ! : ℂ) * ((n + k)! : ℂ)) =
            ((n + 2 * k)! : ℂ) := by
          exact_mod_cast hnat
        have hd1 : ((n + 2 * k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n + 2 * k).factorial_ne_zero
        have hd2 : (k ! : ℂ) * ((n + k)! : ℂ) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
            (Nat.cast_ne_zero.mpr (n + k).factorial_ne_zero)
        rw [div_eq_div_iff hd1 hd2, one_mul, hcast]
      have hw_pow : w ^ (n + 2 * k) * (1 / 2 : ℂ) ^ (n + 2 * k) * (2 : ℂ) ^ (2 * k) =
          (w / 2) ^ n * (w ^ 2) ^ k := by
        calc w ^ (n + 2 * k) * (1 / 2 : ℂ) ^ (n + 2 * k) * (2 : ℂ) ^ (2 * k)
            = (w / 2) ^ (n + 2 * k) * (2 : ℂ) ^ (2 * k) := by
                rw [← mul_pow]; congr 2; ring
          _ = (w / 2) ^ n * ((w / 2) ^ (2 * k) * (2 : ℂ) ^ (2 * k)) := by rw [pow_add]; ring
          _ = (w / 2) ^ n * (w ^ 2) ^ k := by
                rw [← mul_pow, div_mul_cancel₀ _ two_ne_zero, pow_mul]
      simp only [ordinaryHypergeometricCoefficient]
      calc ((w / 2) ^ n * (ascPochhammer ℂ n).eval (t : ℂ) / (n ! : ℂ)) *
            ((k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (((n : ℂ) + (t : ℂ)) / 2) *
              (ascPochhammer ℂ k).eval (((n : ℂ) + (t : ℂ)) / 2 + 1 / 2) *
              ((ascPochhammer ℂ k).eval ((n : ℂ) + 1))⁻¹ * (w ^ 2) ^ k)
          = ((ascPochhammer ℂ n).eval (t : ℂ) *
              ((ascPochhammer ℂ k).eval (((n : ℂ) + (t : ℂ)) / 2) *
                (ascPochhammer ℂ k).eval (((n : ℂ) + (t : ℂ)) / 2 + 1 / 2))) *
              (1 / ((k ! : ℂ) * ((n + k)! : ℂ))) * ((w / 2) ^ n * (w ^ 2) ^ k) := by
              rw [← hdenom]
              simp only [div_eq_mul_inv, mul_inv]
              ring
        _ = ((ascPochhammer ℂ (n + 2 * k)).eval (t : ℂ) / ((n + 2 * k)! : ℂ)) *
              w ^ (n + 2 * k) *
              ((1 / 2 : ℂ) ^ (n + 2 * k) * (((n + 2 * k).choose k : ℕ) : ℂ)) := by
              rw [hpoch_add, ← hchoose_fac, ← hw_pow]; ring
    have hsum_scaled := hhasSum.mul_left (1 / (Real.pi : ℂ))
    rw [← hsum_scaled.tsum_eq, ← hpref_sum.tsum_eq]
    have hinj : Function.Injective (fun k : ℕ ↦ n + 2 * k) := fun k₁ k₂ h ↦ by
      dsimp only at h
      omega
    have hrhs_tsum :
        ∑' m : ℕ, (1 / (Real.pi : ℂ)) * ∫ ψ in (0 : ℝ)..Real.pi, F m ψ =
          ∑' k : ℕ, (1 / (Real.pi : ℂ)) * ∫ ψ in (0 : ℝ)..Real.pi, F (n + 2 * k) ψ := by
      refine (hinj.tsum_eq fun m hm ↦ ?_).symm
      rw [Function.mem_support, hterm_int m] at hm
      have hcond : n ≤ m ∧ (m - n) % 2 = 0 := by
        by_contra hnc
        exact hm (ite_eq_right_iff.mpr fun h ↦ absurd h hnc)
      exact ⟨(m - n) / 2, by dsimp only; omega⟩
    rw [hrhs_tsum]
    exact tsum_congr hterm_eq

/-- Trigonometric integral representation of the backward discrete $I$-Bessel function:
$$\overline{I}_n^c(t) = \frac{1}{\pi} \int_0^\pi \cos(n\theta)(1 - c\cos\theta)^{-t}
  \, d\theta$$
for all $n \in \mathbb{N}_0$, $c \in \mathbb{R}$ with $|c| < 1$, and $t \in \mathbb{N}_0$. -/
theorem backDiscreteI_eq_integral (n : ℕ) {c : ℝ} (hc : |c| < 1) (t : ℕ) :
    backDiscreteI n c t =
      (1 / (Real.pi : ℂ)) *
        ∫ ψ in (0 : ℝ)..Real.pi,
          (Real.cos ((n : ℝ) * ψ) : ℂ) * (1 - (c : ℂ) * (Real.cos ψ : ℂ)) ^ (-(t : ℤ)) :=
  backDiscreteI_eq_integral_of_norm_lt_one n (by simpa [Complex.norm_real] using hc) t

/-- `backDiscreteJ n · t` is complex-analytic on the horizontal strip `{z : ℂ | |z.im| < 1}`. -/
theorem analyticOnNhd_backDiscreteJ_strip (n : ℕ) (t : ℤ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ backDiscreteJ n z t) {z : ℂ | |z.im| < 1} := by
  intro z hz
  have hslit : 1 - (-z ^ 2) ∈ slitPlane := by
    rw [sub_neg_eq_add, mem_slitPlane_iff]
    by_cases him : (1 + z ^ 2).im = 0
    · left
      simp only [add_im, one_im, zero_add, sq, mul_im] at him
      have hre : (1 + z ^ 2).re = 1 + z.re ^ 2 - z.im ^ 2 := by
        simp only [add_re, one_re, sq, mul_re]; ring
      have hzim_sq : z.im ^ 2 < 1 := by
        nlinarith [sq_abs z.im, abs_nonneg z.im, show |z.im| < 1 from hz]
      rw [hre]
      rcases mul_eq_zero.mp (show 2 * (z.re * z.im) = 0 by linarith) with h2 | hri
      · norm_num at h2
      · rcases mul_eq_zero.mp hri with hr | hi
        · rw [hr]; nlinarith [sq_nonneg z.re]
        · rw [hi]; nlinarith [sq_nonneg z.re]
    · exact Or.inr him
  have hana_sq : AnalyticAt ℂ (fun u : ℂ ↦ -u ^ 2) z := (analyticAt_id.pow 2).neg
  have hana_hyp : AnalyticAt ℂ (fun u : ℂ ↦ hypergeomHalfShift n t (-u ^ 2)) z :=
    (analyticOnNhd_hypergeomHalfShift n t (-z ^ 2) hslit).comp (f := fun u : ℂ ↦ -u ^ 2) hana_sq
  have hana_pref : AnalyticAt ℂ
      (fun u : ℂ ↦ (u / 2) ^ n * (ascPochhammer ℂ n).eval (t : ℂ) / (n ! : ℂ)) z :=
    (((analyticAt_id.div analyticAt_const two_ne_zero).pow n).mul analyticAt_const).div
      analyticAt_const (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  exact hana_pref.mul hana_hyp

/-- Trigonometric integral representation of the backward discrete $J$-Bessel function on the
strip $|\mathrm{Im}(c)| < 1$:
$$\overline{J}_n^c(t) = \frac{(-i)^n}{\pi} \int_0^\pi \cos(n\theta)(1 - ic\cos\theta)^{-t}
  \, d\theta$$
for all $n \in \mathbb{N}_0$, $c \in \mathbb{C}$ with $|\mathrm{Im}(c)| < 1$, and
$t \in \mathbb{N}_0$. -/
theorem backDiscreteJ_eq_integral_of_abs_im_lt_one (n : ℕ) {c : ℂ} (hc : |c.im| < 1) (t : ℕ) :
    backDiscreteJ n c t =
      ((-Complex.I) ^ n / Real.pi) *
        ∫ ψ in (0 : ℝ)..Real.pi,
          (Real.cos ((n : ℝ) * ψ) : ℂ) *
            (1 - Complex.I * c * (Real.cos ψ : ℂ)) ^ (-(t : ℤ)) := by
  let U : Set ℂ := {z : ℂ | |z.im| < 1}
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hU_conv : Convex ℝ U := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    change |(a • z₁ + b • z₂).im| < 1
    simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; change |z₂.im| < 1 at hz₂; simpa using hz₂
    · calc |a * z₁.im + b * z₂.im|
          ≤ |a * z₁.im| + |b * z₂.im| := abs_add_le _ _
        _ = a * |z₁.im| + b * |z₂.im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * 1 + b * 1 := by
            have h1 : a * |z₁.im| < a * 1 := mul_lt_mul_of_pos_left hz₁ ha_pos
            have h2 : b * |z₂.im| ≤ b * 1 := mul_le_mul_of_nonneg_left (le_of_lt hz₂) hb
            linarith
        _ = 1 := by linarith
  let lhs : ℂ → ℂ := fun z ↦ backDiscreteJ n z t
  let rhs : ℂ → ℂ := fun z ↦
    ((-Complex.I) ^ n / Real.pi) *
      ∫ ψ in (0 : ℝ)..Real.pi,
        (Real.cos ((n : ℝ) * ψ) : ℂ) * (1 - Complex.I * z * (Real.cos ψ : ℂ)) ^ (-(t : ℤ))
  have hlhs_ana : AnalyticOnNhd ℂ lhs U := analyticOnNhd_backDiscreteJ_strip n t
  have hrhs_ana : AnalyticOnNhd ℂ rhs U := by
    refine DifferentiableOn.analyticOnNhd (fun z₀ hz₀ ↦ ?_) hU_open
    have hz₀_im : |z₀.im| < 1 := hz₀
    set δ : ℝ := (1 - |z₀.im|) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hre_lower : ∀ z ∈ Metric.ball z₀ δ, ∀ ψ : ℝ,
        δ ≤ (1 - Complex.I * z * (Real.cos ψ : ℂ)).re := by
      intro z hz ψ
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have him_diff : |z.im - z₀.im| ≤ ‖z - z₀‖ := by simpa using Complex.abs_im_le_norm (z - z₀)
      have hzim : |z.im| ≤ |z₀.im| + δ := by
        calc |z.im| = |(z.im - z₀.im) + z₀.im| := by ring_nf
          _ ≤ |z.im - z₀.im| + |z₀.im| := abs_add_le _ _
          _ ≤ δ + |z₀.im| := by linarith
          _ = |z₀.im| + δ := add_comm _ _
      have hre_eq : (1 - Complex.I * z * (Real.cos ψ : ℂ)).re = 1 + z.im * Real.cos ψ := by
        simp [sub_re, mul_re, Complex.cos_ofReal_re]
      rw [hre_eq]
      have habs : |z.im * Real.cos ψ| ≤ |z₀.im| + δ := by
        rw [abs_mul]
        exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one ψ)) hzim
      have h1 := (abs_le.mp habs).1
      dsimp [δ] at h1 ⊢
      linarith
    let F : ℂ → ℝ → ℂ := fun z ψ ↦
      (Real.cos ((n : ℝ) * ψ) : ℂ) * (1 - Complex.I * z * (Real.cos ψ : ℂ)) ^ (-(t : ℂ))
    let F' : ℂ → ℝ → ℂ := fun z ψ ↦
      (Real.cos ((n : ℝ) * ψ) : ℂ) *
        ((-(t : ℂ)) * (1 - Complex.I * z * (Real.cos ψ : ℂ)) ^ (-(t : ℂ) - 1) *
          (-Complex.I * (Real.cos ψ : ℂ)))
    let B : ℝ := ‖(-(t : ℂ))‖ * δ ^ (-(t : ℝ) - 1)
    have hdiff_pt : ∀ ψ : ℝ, ∀ z ∈ Metric.ball z₀ δ, HasDerivAt (F · ψ) (F' z ψ) z := by
      intro ψ z hz
      have hre := hre_lower z hz ψ
      have hslit : 1 - Complex.I * z * (Real.cos ψ : ℂ) ∈ slitPlane :=
        mem_slitPlane_iff.mpr (Or.inl (by linarith))
      have hlin : HasDerivAt (fun u : ℂ ↦ 1 - Complex.I * u * (Real.cos ψ : ℂ))
          (-Complex.I * (Real.cos ψ : ℂ)) z := by
        have h1 : HasDerivAt (fun u : ℂ ↦ Complex.I * u * (Real.cos ψ : ℂ))
            (Complex.I * 1 * (Real.cos ψ : ℂ)) z :=
          ((hasDerivAt_id z).const_mul Complex.I).mul_const _
        exact ((hasDerivAt_const z (1 : ℂ)).sub h1).congr_deriv (by ring)
      have hpow : HasDerivAt (fun u : ℂ ↦ (1 - Complex.I * u * (Real.cos ψ : ℂ)) ^ (-(t : ℂ)))
          ((-(t : ℂ)) * (1 - Complex.I * z * (Real.cos ψ : ℂ)) ^ (-(t : ℂ) - 1) *
            (-Complex.I * (Real.cos ψ : ℂ))) z :=
        hlin.cpow_const hslit
      exact hpow.const_mul (Real.cos ((n : ℝ) * ψ) : ℂ)
    have hbound_pt : ∀ ψ : ℝ, ∀ z ∈ Metric.ball z₀ δ, ‖F' z ψ‖ ≤ B := by
      intro ψ z hz
      have hre := hre_lower z hz ψ
      have hnorm_ge : δ ≤ ‖1 - Complex.I * z * (Real.cos ψ : ℂ)‖ :=
        le_trans hre (Complex.re_le_norm _)
      dsimp only [F', B]
      rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_mul, norm_neg, norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        show -(t : ℂ) - 1 = ((-(t : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
      have hpow_le : ‖1 - Complex.I * z * (Real.cos ψ : ℂ)‖ ^ (-(t : ℝ) - 1) ≤
          δ ^ (-(t : ℝ) - 1) :=
        Real.rpow_le_rpow_of_nonpos hδ_pos hnorm_ge (by linarith [t.cast_nonneg (α := ℝ)])
      have h1 : |Real.cos ((n : ℝ) * ψ)| ≤ 1 := Real.abs_cos_le_one _
      have h2 : |Real.cos ψ| ≤ 1 := Real.abs_cos_le_one _
      calc |Real.cos ((n : ℝ) * ψ)| *
            (‖(t : ℂ)‖ * ‖1 - Complex.I * z * (Real.cos ψ : ℂ)‖ ^ (-(t : ℝ) - 1) *
              |Real.cos ψ|)
          ≤ 1 * (‖(t : ℂ)‖ * δ ^ (-(t : ℝ) - 1) * 1) := by
            gcongr
        _ = ‖(t : ℂ)‖ * δ ^ (-(t : ℝ) - 1) := by ring
    have hF_cont : ∀ z ∈ Metric.ball z₀ δ, Continuous (F z) := by
      intro z hz
      rw [continuous_iff_continuousAt]
      intro ψ
      refine (Complex.continuous_ofReal.continuousAt.comp (Real.continuous_cos.continuousAt.comp
        (continuousAt_const.mul continuousAt_id))).mul ?_
      refine ContinuousAt.cpow ?_ continuousAt_const ?_
      · exact continuousAt_const.sub (continuousAt_const.mul
          (Complex.continuous_ofReal.continuousAt.comp Real.continuous_cos.continuousAt))
      · exact mem_slitPlane_iff.mpr (Or.inl (by linarith [hre_lower z hz ψ]))
    have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Ι 0 Real.pi)) := by
      filter_upwards [Metric.ball_mem_nhds z₀ hδ_pos] with z hz
      exact (hF_cont z hz).aestronglyMeasurable
    have hF'_cont : Continuous (F' z₀) := by
      rw [continuous_iff_continuousAt]
      intro ψ
      refine (Complex.continuous_ofReal.continuousAt.comp (Real.continuous_cos.continuousAt.comp
        (continuousAt_const.mul continuousAt_id))).mul ?_
      refine ((continuousAt_const.mul ?_).mul (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp Real.continuous_cos.continuousAt)))
      refine ContinuousAt.cpow ?_ continuousAt_const ?_
      · exact continuousAt_const.sub (continuousAt_const.mul
          (Complex.continuous_ofReal.continuousAt.comp Real.continuous_cos.continuousAt))
      · exact mem_slitPlane_iff.mpr
          (Or.inl (by linarith [hre_lower z₀ (Metric.mem_ball_self hδ_pos) ψ]))
    have hderiv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ hδ_pos) hF_meas
      ((hF_cont z₀ (Metric.mem_ball_self hδ_pos)).intervalIntegrable 0 Real.pi)
      hF'_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ψ _ z hz ↦ hbound_pt ψ z hz)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun ψ _ z hz ↦ hdiff_pt ψ z hz)).2
    have hrhs_eq : (fun u : ℂ ↦ ∫ ψ in (0 : ℝ)..Real.pi, F u ψ) =
        fun u : ℂ ↦ ∫ ψ in (0 : ℝ)..Real.pi,
          (Real.cos ((n : ℝ) * ψ) : ℂ) * (1 - Complex.I * u * (Real.cos ψ : ℂ)) ^ (-(t : ℤ)) := by
      ext u
      refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
      dsimp only [F]
      rw [← Complex.cpow_intCast, Int.cast_neg, Int.cast_natCast]
    rw [hrhs_eq] at hderiv
    exact (hderiv.const_mul ((-Complex.I) ^ n / Real.pi)).differentiableAt.differentiableWithinAt
  have hagree : ∀ z ∈ Metric.ball (0 : ℂ) 1, lhs z = rhs z := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hiz : ‖Complex.I * z‖ < 1 := by simpa using hz
    have hrel : backDiscreteJ n z t = (-Complex.I) ^ n * backDiscreteI n (Complex.I * z) t := by
      have hiz_sq : (Complex.I * z) ^ 2 = -z ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
      rw [backDiscreteJ_def, backDiscreteI_def, hiz_sq]
      have hpow : (-Complex.I) ^ n * (Complex.I * z / 2) ^ n = (z / 2) ^ n := by
        rw [← mul_pow]; congr 1
        calc -Complex.I * (Complex.I * z / 2) = -(Complex.I ^ 2) * (z / 2) := by ring
          _ = z / 2 := by rw [Complex.I_sq]; ring
      rw [← hpow]; ring
    dsimp only [lhs, rhs]
    rw [hrel, backDiscreteI_eq_integral_of_norm_lt_one n hiz t]
    ring
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), lhs z = rhs z := by
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), lhs z = rhs z := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
      exact hagree z hz
    exact (hev.filter_mono nhdsWithin_le_nhds).frequently
  have h0U : (0 : ℂ) ∈ U := by simp [U]
  have hcU : c ∈ U := hc
  exact hlhs_ana.eqOn_of_preconnected_of_frequently_eq hrhs_ana hU_conv.isPreconnected
    h0U hfreq hcU

/-- Trigonometric integral representation of the backward discrete $J$-Bessel function:
$$\overline{J}_n^c(t) = \frac{(-i)^n}{\pi} \int_0^\pi \cos(n\theta)(1 - ic\cos\theta)^{-t}
  \, d\theta$$
for all $n \in \mathbb{N}_0$, $c \in \mathbb{R}$, and $t \in \mathbb{N}_0$. -/
theorem backDiscreteJ_eq_integral (n : ℕ) (c : ℝ) (t : ℕ) :
    backDiscreteJ n c t =
      ((-Complex.I) ^ n / Real.pi) *
        ∫ ψ in (0 : ℝ)..Real.pi,
          (Real.cos ((n : ℝ) * ψ) : ℂ) *
            (1 - Complex.I * (c : ℂ) * (Real.cos ψ : ℂ)) ^ (-(t : ℤ)) :=
  backDiscreteJ_eq_integral_of_abs_im_lt_one n (by simp) t

end IntegralRepresentations

end Papers.arxiv_2306_14656
