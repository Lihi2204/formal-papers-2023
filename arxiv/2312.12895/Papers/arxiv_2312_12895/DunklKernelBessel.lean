module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Junker, "On the Path Integral
   Formulation of Wigner-Dunkl Quantum Mechanics", arXiv:2312.12895,
   https://arxiv.org/abs/2312.12895, DOI: https://doi.org/10.1088/1751-8121/ad213d. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12895.DunklKernel
public import PaperLib.Analysis.Fourier.BesselHankel.Kernel
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Confluent Hypergeometric, Bessel, and Hankel Representations of `E_ν`

Formalization of the confluent hypergeometric (`₁F₁`), modified Bessel (`I_α`), Bessel (`J_α`),
and `hankelKernel1D` identities for the one-dimensional Dunkl kernel (`\eqref{E_v2}`,
`\eqref{Ereal}`, `\eqref{Ecompl}`) from Section 2.1 of Georg Junker, *"On the Path Integral
Formulation of Wigner-Dunkl Quantum Mechanics"* (`arXiv:2312.12895v1`), under standard Lean axioms.

## Main declarations

* `dunklKernel_eq_exp_neg_mul_kummerM`, `dunklKernel_eq_exp_mul_kummerM`: Kummer `₁F₁` formulas.
* `dunklKernel_ofReal_eq_besselI`, `dunklKernel_ofReal_pos_eq_besselI`,
  `dunklKernel_ofReal_neg_eq_besselI`: real-axis modified Bessel formulas.
* `dunklKernel_I_mul_ofReal_eq_hankelKernel1D`, `dunklKernel_I_mul_ofReal_even_part`,
  `dunklKernel_I_mul_ofReal_odd_part`, `dunklKernel_I_mul_ofReal_eq_besselJ`: imaginary-axis
  `hankelKernel1D` and Bessel `J` representations.
-/

public section

noncomputable section

open Filter Finset MeasureTheory
open scoped Nat NNReal Real Topology

namespace Papers.arxiv_2312_12895

/-- Non-vanishing of `2ν + 1 + n` for `ν > -1/2` and `n : ℕ`. -/
theorem kummer_b_ne_zero {ν : ℝ} (hν : -1 / 2 < ν) (n : ℕ) :
    (2 * (ν : ℂ) + 1) + n ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
    Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, Complex.one_re,
    Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Differential-difference Kummer recurrence underlying the Dunkl ODE for `E_ν`. -/
theorem kummerM_dunkl_relation {ν : ℝ} (hν : -1 / 2 < ν) (w : ℂ) :
    -w * Complex.kummerM ((ν : ℂ) + 1) (2 * (ν : ℂ) + 1) w +
        w * (((ν : ℂ) + 1) / (2 * (ν : ℂ) + 1)) *
          Complex.kummerM ((ν : ℂ) + 2) (2 * (ν : ℂ) + 2) w +
        (ν : ℂ) * (Complex.kummerM ((ν : ℂ) + 1) (2 * (ν : ℂ) + 1) w -
          Complex.kummerM (ν : ℂ) (2 * (ν : ℂ) + 1) w) = 0 := by
  set a : ℂ := (ν : ℂ) + 1
  set b : ℂ := 2 * (ν : ℂ) + 1
  have hb : ∀ n : ℕ, b + n ≠ 0 := kummer_b_ne_zero hν
  have hb1 : ∀ n : ℕ, b + 1 + n ≠ 0 := fun n h ↦
    hb (n + 1) (by push_cast; linear_combination h)
  have hb0 : b ≠ 0 := by simpa using hb 0
  have ha1 := Complex.hasSum_kummerM a hb w
  have ha0 := Complex.hasSum_kummerM (ν : ℂ) hb w
  have ha2 := Complex.hasSum_kummerM (a + 1) hb1 w
  have hw1 : HasSum (fun n : ℕ ↦ if n = 0 then 0 else
      ((ascPochhammer ℂ (n - 1)).eval a /
        ((ascPochhammer ℂ (n - 1)).eval b * ((n - 1)! : ℂ))) * w ^ n)
      (w * Complex.kummerM a b w) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
      Nat.add_sub_cancel]
    exact (ha1.mul_left w).congr_fun fun m ↦ by rw [pow_succ]; ring
  have hw2 : HasSum (fun n : ℕ ↦ if n = 0 then 0 else
      (a / b) * ((ascPochhammer ℂ (n - 1)).eval (a + 1) /
        ((ascPochhammer ℂ (n - 1)).eval (b + 1) * ((n - 1)! : ℂ))) * w ^ n)
      (w * (a / b) * Complex.kummerM (a + 1) (b + 1) w) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
      Nat.add_sub_cancel]
    exact (ha2.mul_left (w * (a / b))).congr_fun fun m ↦ by rw [pow_succ]; ring
  rw [show (ν : ℂ) + 2 = a + 1 by simp only [a]; ring,
    show 2 * (ν : ℂ) + 2 = b + 1 by simp only [b]; ring, neg_mul]
  refine (((hw1.neg).add hw2).add ((ha1.sub ha0).mul_left (ν : ℂ))).unique
    ((hasSum_zero (α := ℂ)).congr_fun fun n ↦ ?_)
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hpa : a * (ascPochhammer ℂ m).eval (a + 1) = (ascPochhammer ℂ m).eval a * (a + m) := by
      have hs := congrArg (Polynomial.eval a) (ascPochhammer_succ_left ℂ m)
      have hs' : (ascPochhammer ℂ (m + 1)).eval a = a * (ascPochhammer ℂ m).eval (a + 1) := by
        simpa [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_one] using hs
      rw [← hs', ascPochhammer_succ_eval]
    have hpb : b * (ascPochhammer ℂ m).eval (b + 1) = (ascPochhammer ℂ m).eval b * (b + m) := by
      have hs := congrArg (Polynomial.eval b) (ascPochhammer_succ_left ℂ m)
      have hs' : (ascPochhammer ℂ (m + 1)).eval b = b * (ascPochhammer ℂ m).eval (b + 1) := by
        simpa [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_one] using hs
      rw [← hs', ascPochhammer_succ_eval]
    have hpa' : (ascPochhammer ℂ (m + 1)).eval (ν : ℂ) =
        (ν : ℂ) * (ascPochhammer ℂ m).eval a := by
      have hs := congrArg (Polynomial.eval (ν : ℂ)) (ascPochhammer_succ_left ℂ m)
      simpa [a, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_one] using hs
    have hbm : (ascPochhammer ℂ m).eval b ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, _, hk⟩; exact hb k (by linear_combination hk)
    have hbm1 : (ascPochhammer ℂ m).eval b * (b + m) ≠ 0 := by
      rw [← ascPochhammer_succ_eval, Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, _, hk⟩; exact hb k (by linear_combination hk)
    have hm0 : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm_ne : ((m : ℂ) + 1) ≠ 0 := by
      intro h; have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hfac : ((m + 1)! : ℂ) = ((m : ℂ) + 1) * (m ! : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [ascPochhammer_succ_eval m, ascPochhammer_succ_eval m, hpa', hfac]
    have hdiv : a / b * ((ascPochhammer ℂ m).eval (a + 1) /
        ((ascPochhammer ℂ m).eval (b + 1) * (m ! : ℂ))) =
        (a * (ascPochhammer ℂ m).eval (a + 1)) /
          ((b * (ascPochhammer ℂ m).eval (b + 1)) * (m ! : ℂ)) := by ring
    rw [hdiv, hpa, hpb]
    field_simp [hb0, hb m, hbm, hbm1, hm0, hm_ne]
    simp only [a, b]; ring

/-- First confluent hypergeometric representation of the Dunkl kernel (`\eqref{E_v2}`):
`E_ν(z) = exp (-z) * ₁F₁(ν + 1; 2ν + 1; 2z)` for `ν > -1/2`. -/
theorem dunklKernel_eq_exp_neg_mul_kummerM {ν : ℝ} (hν : -1 / 2 < ν) (z : ℂ) :
    dunklKernel ν z =
      Complex.exp (-z) * Complex.kummerM ((ν : ℂ) + 1) (2 * (ν : ℂ) + 1) (2 * z) := by
  set a : ℂ := (ν : ℂ) + 1
  set b : ℂ := 2 * (ν : ℂ) + 1
  have hb : ∀ n : ℕ, b + n ≠ 0 := kummer_b_ne_zero hν
  let f : ℕ → ℂ := fun j ↦ (-1 : ℂ) ^ j / (j ! : ℂ)
  let g : ℕ → ℂ := fun k ↦
    (ascPochhammer ℂ k).eval a / ((ascPochhammer ℂ k).eval b * (k ! : ℂ)) * 2 ^ k
  let c : ℕ → ℂ := fun n ↦ ∑ k ∈ range (n + 1), f (n - k) * g k
  let y : ℂ → ℂ := fun w ↦ Complex.exp (-w) * Complex.kummerM a b (2 * w)
  let M : ℝ := max 1 ((ν + 1) / (2 * ν + 1))
  have hMpos : 0 < M := lt_max_of_lt_left zero_lt_one
  have hg_le (k : ℕ) : ‖g k‖ ≤ (2 * M) ^ k / (k ! : ℝ) := by
    have hratio : ‖(ascPochhammer ℂ k).eval a / (ascPochhammer ℂ k).eval b‖ ≤ M ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, norm_mul, pow_succ]
        have hstep : ‖(a + k) / (b + k)‖ ≤ M := by
          rw [show (a + (k : ℂ)) / (b + k) = (((ν + 1 + k) / (2 * ν + 1 + k) : ℝ) : ℂ) by
            simp only [a, b]; push_cast; ring, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
          rcases le_or_gt (ν + 1) (2 * ν + 1) with hle | hgt
          · exact (div_le_one (by linarith : 0 < 2 * ν + 1 + k)).mpr (by linarith) |>.trans
              (le_max_left _ _)
          · refine le_trans ?_ (le_max_right _ _)
            rw [div_le_div_iff₀ (by linarith : 0 < 2 * ν + 1 + k) (by linarith : 0 < 2 * ν + 1)]
            nlinarith [Nat.cast_nonneg (α := ℝ) k]
        exact mul_le_mul ih hstep (norm_nonneg _) (pow_nonneg hMpos.le k)
    rw [show g k = ((ascPochhammer ℂ k).eval a / (ascPochhammer ℂ k).eval b) *
      (2 ^ k / (k ! : ℂ)) by simp only [g]; ring]
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_ofNat, Complex.norm_natCast]
    calc (‖(ascPochhammer ℂ k).eval a‖ / ‖(ascPochhammer ℂ k).eval b‖) * ((2 : ℝ) ^ k / (k ! : ℝ))
        ≤ M ^ k * ((2 : ℝ) ^ k / (k ! : ℝ)) := by
          rw [← norm_div]; exact mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = (2 * M) ^ k / (k ! : ℝ) := by rw [mul_pow]; ring
  have hc_le (n : ℕ) : ‖c n‖ ≤ (1 + 2 * M) ^ n / (n ! : ℝ) := by
    calc ‖c n‖ ≤ ∑ k ∈ range (n + 1), ‖f (n - k)‖ * ‖g k‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ (norm_mul _ _).le)
      _ ≤ ∑ k ∈ range (n + 1), ((1 : ℝ) / ((n - k)! : ℝ)) * ((2 * M) ^ k / (k ! : ℝ)) := by
          refine sum_le_sum fun k _ ↦ mul_le_mul ?_ (hg_le k) (norm_nonneg _) (by positivity)
          simp [f]
      _ = (∑ k ∈ range (n + 1), (n.choose k : ℝ) * (2 * M) ^ k * 1 ^ (n - k)) / (n ! : ℝ) := by
          rw [sum_div]; refine sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have hch : ((n.choose k * k ! * (n - k)! : ℕ) : ℝ) = (n ! : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
          push_cast at hch
          have hck0 : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
          have hk0 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
          have hnk0 : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
          have hn0 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
          rw [← hch]; field_simp [hck0, hk0, hnk0, hn0]; ring
      _ = (1 + 2 * M) ^ n / (n ! : ℝ) := by
          rw [add_comm 1 (2 * M), add_pow]; congr 1; refine sum_congr rfl fun k _ ↦ by ring
  have hc_norm (R : ℝ) (hR : 0 ≤ R) : Summable fun n : ℕ ↦ ‖c n‖ * R ^ n := by
    refine ((Real.summable_pow_div_factorial ((1 + 2 * M) * R)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_)
    rw [mul_pow, div_eq_mul_inv, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hc_le n) (pow_nonneg hR n)
  have hy_hasSum (w : ℂ) : HasSum (fun n : ℕ ↦ c n * w ^ n) (y w) := by
    have hfw : HasSum (fun j : ℕ ↦ f j * w ^ j) (Complex.exp (-w)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp (-w)).congr_fun fun j ↦ by
        rw [show (-w) ^ j = (-1 : ℂ) ^ j * w ^ j by rw [← mul_pow, neg_one_mul]]
        simp only [f]; ring
    have hgw : HasSum (fun k : ℕ ↦ g k * w ^ k) (Complex.kummerM a b (2 * w)) :=
      (Complex.hasSum_kummerM a hb (2 * w)).congr_fun fun k ↦ by simp only [g, mul_pow]; ring
    have hfw_n : Summable fun j : ℕ ↦ ‖f j * w ^ j‖ :=
      (Real.summable_pow_div_factorial ‖w‖).congr fun j ↦ by simp [f]; ring
    have hgw_n : Summable fun k : ℕ ↦ ‖g k * w ^ k‖ :=
      (Real.summable_pow_div_factorial (2 * M * ‖w‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun k ↦ by
          calc ‖g k * w ^ k‖ = ‖g k‖ * ‖w‖ ^ k := by rw [norm_mul, norm_pow]
            _ ≤ ((2 * M) ^ k / (k ! : ℝ)) * ‖w‖ ^ k :=
                mul_le_mul_of_nonneg_right (hg_le k) (pow_nonneg (norm_nonneg w) k)
            _ = (2 * M * ‖w‖) ^ k / (k ! : ℝ) := by rw [mul_pow]; ring
    have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hfw_n hgw_n
    rw [hfw.tsum_eq, hgw.tsum_eq] at hprod
    have hcsum : Summable fun n : ℕ ↦ c n * w ^ n :=
      Summable.of_norm ((hc_norm ‖w‖ (norm_nonneg w)).congr fun n ↦ by rw [norm_mul, norm_pow])
    have hts : ∑' n : ℕ, c n * w ^ n = y w := by
      have hterm (n : ℕ) :
          c n * w ^ n = ∑ k ∈ range (n + 1), f k * w ^ k * (g (n - k) * w ^ (n - k)) := by
        simp only [c, sum_mul]
        rw [← sum_range_reflect (fun k ↦ f k * w ^ k * (g (n - k) * w ^ (n - k))) (n + 1)]
        refine sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
        simp only [Nat.add_succ_sub_one, add_zero, Nat.sub_sub_self hjn]
        rw [show w ^ n = w ^ (n - j) * w ^ j by rw [← pow_add, Nat.sub_add_cancel hjn]]
        ring
      rw [tsum_congr hterm, ← hprod]
    rw [← hts]; exact hcsum.hasSum
  have hy_deriv (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 2) :
      HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * c (n + 1) * w ^ n) (deriv y w) := by
    have hyfun : y = fun u ↦ ∑' n : ℕ, c n * u ^ n := funext fun u ↦ (hy_hasSum u).tsum_eq.symm
    have hd := Complex.hasSum_deriv_of_summable_norm (hc_norm 2 zero_le_two)
      (F := fun n u ↦ c n * u ^ n) (U := Metric.ball 0 2)
      (fun n ↦ ((differentiable_pow n).const_mul _).differentiableOn) Metric.isOpen_ball
      (fun n u hu ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hu
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu.le n) (norm_nonneg _))
      hw
    rw [hyfun]; convert (hasSum_nat_add_iff' 1).mpr hd using 1
    · ext n; simp only [deriv_const_mul_field', deriv_pow_field, add_tsub_cancel_right]
      push_cast; ring
    · simp
  have hy_ode (w : ℂ) : w * deriv y w + (ν : ℂ) * (y w - y (-w)) - w * y w = 0 := by
    have hdy : HasDerivAt y
        (-Complex.exp (-w) * Complex.kummerM a b (2 * w) +
          2 * Complex.exp (-w) * (a / b) * Complex.kummerM (a + 1) (b + 1) (2 * w)) w := by
      have h1 : HasDerivAt (fun u : ℂ ↦ Complex.exp (-u)) (-Complex.exp (-w)) w := by
        simpa using (hasDerivAt_id' w).neg.cexp
      have h2 : HasDerivAt (fun u : ℂ ↦ Complex.kummerM a b (2 * u))
          ((a / b * Complex.kummerM (a + 1) (b + 1) (2 * w)) * 2) w :=
        (Complex.hasDerivAt_kummerM a hb (2 * w)).comp w
          (((hasDerivAt_id' w).const_mul (2 : ℂ)).congr_deriv (by ring))
      exact (h1.mul h2).congr_deriv (by ring)
    have hyn : y (-w) = Complex.exp (-w) * Complex.kummerM (ν : ℂ) b (2 * w) := by
      simp only [y, neg_neg, mul_neg]
      rw [show -(2 * w) = -(2 * w) from rfl,
        Complex.kummerM_kummer_transform a hb (-(2 * w)), neg_neg,
        show b - a = (ν : ℂ) by simp only [a, b]; ring, ← mul_assoc, ← Complex.exp_add]
      congr 2; ring
    rw [hdy.deriv, hyn]
    have hrel := kummerM_dunkl_relation hν (2 * w)
    rw [show (ν : ℂ) + 2 = a + 1 by simp only [a]; ring,
      show 2 * (ν : ℂ) + 2 = b + 1 by simp only [b]; ring,
      show 2 * (ν : ℂ) + 1 = b by rfl, show (ν : ℂ) + 1 = a by rfl] at hrel
    dsimp only [y]; linear_combination Complex.exp (-w) * hrel
  let d : ℕ → ℂ := fun n ↦ dunklNum (ν : ℂ) n * c n - (if n = 0 then 0 else c (n - 1))
  have hd_zero (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 2) : HasSum (fun n ↦ d n * w ^ n) 0 := by
    have hzd : HasSum (fun n : ℕ ↦ (n : ℂ) * c n * w ^ n) (w * deriv y w) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
      exact ((hy_deriv w hw).mul_left w).congr_fun fun m ↦ by rw [pow_succ]; push_cast; ring
    have hzref : HasSum (fun n : ℕ ↦ (ν : ℂ) * (1 - (-1 : ℂ) ^ n) * c n * w ^ n)
        ((ν : ℂ) * (y w - y (-w))) :=
      (((hy_hasSum w).sub (hy_hasSum (-w))).mul_left (ν : ℂ)).congr_fun fun n ↦ by
        rw [neg_pow w n]; ring
    have hzy : HasSum (fun n : ℕ ↦ (if n = 0 then 0 else c (n - 1)) * w ^ n) (w * y w) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [range_one, sum_singleton, ↓reduceIte, zero_mul, sub_zero, Nat.add_one_ne_zero,
        Nat.add_sub_cancel]
      exact ((hy_hasSum w).mul_left w).congr_fun fun m ↦ by rw [pow_succ]; ring
    have hsum : HasSum (fun n : ℕ ↦ d n * w ^ n)
        (w * deriv y w + (ν : ℂ) * (y w - y (-w)) - w * y w) :=
      ((hzd.add hzref).sub hzy).congr_fun fun n ↦ by
        dsimp only [d]; rw [dunklNum_def]; ring
    rwa [hy_ode w] at hsum
  have hd_norm (r : ℝ≥0) :
      Summable fun n ↦ ‖(FormalMultilinearSeries.ofScalars ℂ d) n‖ * (r : ℝ) ^ n := by
    have hdn : Summable fun n : ℕ ↦ ‖dunklNum (ν : ℂ) n * c n‖ * (r : ℝ) ^ n := by
      refine ((hc_norm (2 * r) (by positivity)).mul_right (1 + 2 * ‖(ν : ℂ)‖)).of_nonneg_of_le
        (fun _ ↦ by positivity) fun n ↦ ?_
      have hnd : ‖dunklNum (ν : ℂ) n‖ ≤ (2 : ℝ) ^ n * (1 + 2 * ‖(ν : ℂ)‖) := by
        have h1 : ‖dunklNum (ν : ℂ) n‖ ≤ (n : ℝ) + 2 * ‖(ν : ℂ)‖ := by
          rw [dunklNum_def]
          calc ‖(n : ℂ) + (ν : ℂ) * (1 - (-1 : ℂ) ^ n)‖
              ≤ ‖(n : ℂ)‖ + ‖(ν : ℂ)‖ * ‖(1 - (-1 : ℂ) ^ n)‖ :=
                (norm_add_le _ _).trans (by rw [norm_mul])
            _ ≤ (n : ℝ) + ‖(ν : ℂ)‖ * 2 := by
                gcongr; · simp
                · exact (norm_sub_le _ _).trans (by norm_num)
            _ = (n : ℝ) + 2 * ‖(ν : ℂ)‖ := by ring
        have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by
          exact_mod_cast (Nat.lt_pow_self (a := 2) (by omega) : n < 2 ^ n).le
        have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        nlinarith [norm_nonneg (ν : ℂ)]
      rw [norm_mul, mul_pow]
      calc ‖dunklNum (ν : ℂ) n‖ * ‖c n‖ * (r : ℝ) ^ n
          ≤ ((2 : ℝ) ^ n * (1 + 2 * ‖(ν : ℂ)‖)) * ‖c n‖ * (r : ℝ) ^ n := by gcongr
        _ = ‖c n‖ * ((2 : ℝ) ^ n * (r : ℝ) ^ n) * (1 + 2 * ‖(ν : ℂ)‖) := by ring
    have hshift : Summable fun n : ℕ ↦ ‖if n = 0 then (0 : ℂ) else c (n - 1)‖ * (r : ℝ) ^ n := by
      rw [← summable_nat_add_iff 1]
      exact ((hc_norm r r.2).mul_right (r : ℝ)).congr fun n ↦ by simp [pow_succ, mul_assoc]
    refine (hdn.add hshift).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm ℂ d n]
    calc ‖d n‖ * (r : ℝ) ^ n
        ≤ (‖dunklNum (ν : ℂ) n * c n‖ + ‖if n = 0 then (0 : ℂ) else c (n - 1)‖) * (r : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg r.2 n)
      _ = _ := by ring
  have hfps : HasFPowerSeriesOnBall (0 : ℂ → ℂ)
      (FormalMultilinearSeries.ofScalars ℂ d) 0 1 := by
    refine ⟨(FormalMultilinearSeries.radius_eq_top_of_summable_norm _ hd_norm).symm ▸ le_top,
      zero_lt_one, fun {w} hw ↦ ?_⟩
    have hw1 : ‖w‖ < 1 := by
      rw [← ENNReal.ofReal_lt_one, ofReal_norm, ← edist_zero_right]
      exact hw
    have hw2 : w ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    rw [zero_add, Pi.zero_apply]
    exact (hd_zero w hw2).congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  have hd_eq (n : ℕ) : d n = 0 := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq] using
      hfps.hasFPowerSeriesAt.apply_eq_zero n (1 : ℂ)
  have hc0 : c 0 = 1 := by simp [c, f, g]
  have hc_eq (n : ℕ) : c n = (dunklFactorial (ν : ℂ) n)⁻¹ := by
    induction n with
    | zero => simp [hc0]
    | succ m ih =>
      have hrec := sub_eq_zero.mp (hd_eq (m + 1))
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hrec
      have hdn : dunklNum (ν : ℂ) (m + 1) ≠ 0 :=
        dunklNum_ne_zero (by simpa using hν) (Nat.succ_pos m)
      rw [dunklFactorial_succ, mul_inv, ← ih]
      exact (eq_inv_mul_iff_mul_eq₀ hdn).mpr hrec
  refine (hasSum_dunklKernel hν z).unique ((hy_hasSum z).congr_fun fun n ↦ ?_)
  rw [hc_eq n, div_eq_mul_inv, mul_comm]

/-- Second confluent hypergeometric representation of the Dunkl kernel (`\eqref{E_v2}`):
`E_ν(z) = exp z * ₁F₁(ν; 2ν + 1; -2z)` for `ν > -1/2`. -/
theorem dunklKernel_eq_exp_mul_kummerM {ν : ℝ} (hν : -1 / 2 < ν) (z : ℂ) :
    dunklKernel ν z =
      Complex.exp z * Complex.kummerM (ν : ℂ) (2 * (ν : ℂ) + 1) (-2 * z) := by
  have hb : ∀ n : ℕ, (2 * (ν : ℂ) + 1) + n ≠ 0 := kummer_b_ne_zero hν
  rw [dunklKernel_eq_exp_neg_mul_kummerM hν z,
    Complex.kummerM_kummer_transform ((ν : ℂ) + 1) hb (2 * z),
    show 2 * (ν : ℂ) + 1 - ((ν : ℂ) + 1) = (ν : ℂ) by ring,
    ← mul_assoc, ← Complex.exp_add, show -z + 2 * z = z by ring, neg_mul]

/-- Modified Bessel representation of the Dunkl kernel on `ℝ \ {0}` (`\eqref{Ereal}`). -/
theorem dunklKernel_ofReal_eq_besselI {ν : ℝ} (hν : -1 / 2 < ν) {x : ℝ} (hx : x ≠ 0) :
    dunklKernel ν (x : ℂ) =
      ((Real.Gamma (ν + 1 / 2) * (2 / |x|) ^ (ν - 1 / 2) *
        (Real.besselI (ν - 1 / 2) |x| +
          (if 0 < x then (1 : ℝ) else -1) * Real.besselI (ν + 1 / 2) |x|) : ℝ) : ℂ) := by
  have hax : 0 < |x| := abs_pos.mpr hx
  have hax2 : 0 < |x| / 2 := by positivity
  have hsq : ((x : ℂ) ^ 2 / 4) = (((|x| ^ 2 / 4 : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_pow, ← sq_abs x]; push_cast; ring
  have hr1 : Complex.regularizedHGFun 0 {((ν + 1 / 2 : ℝ) : ℂ)} (((|x| ^ 2 / 4 : ℝ) : ℂ)) =
      (((|x| / 2) ^ (1 / 2 - ν) * Real.besselI (ν - 1 / 2) |x| : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
      have h := Real.regularizedHGFun_zero_singleton_ofReal_re_eq_rpow_mul_besselI (ν + 1 / 2) hax
      rw [show 1 - (ν + 1 / 2) = 1 / 2 - ν by ring, show ν + 1 / 2 - 1 = ν - 1 / 2 by ring] at h
      exact h
    · rw [Complex.ofReal_im]
      exact Complex.regularizedHGFun_zero_singleton_ofReal_im (ν + 1 / 2) (|x| ^ 2 / 4)
  have hr3 : Complex.regularizedHGFun 0 {((ν + 3 / 2 : ℝ) : ℂ)} (((|x| ^ 2 / 4 : ℝ) : ℂ)) =
      (((|x| / 2) ^ (-1 / 2 - ν) * Real.besselI (ν + 1 / 2) |x| : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
      have h := Real.regularizedHGFun_zero_singleton_ofReal_re_eq_rpow_mul_besselI (ν + 3 / 2) hax
      rw [show 1 - (ν + 3 / 2) = -1 / 2 - ν by ring, show ν + 3 / 2 - 1 = ν + 1 / 2 by ring] at h
      exact h
    · rw [Complex.ofReal_im]
      exact Complex.regularizedHGFun_zero_singleton_ofReal_im (ν + 3 / 2) (|x| ^ 2 / 4)
  rw [dunklKernel_eq_regularizedHGFun hν (x : ℂ), hsq,
    show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    show (ν : ℂ) + 3 / 2 = ((ν + 3 / 2 : ℝ) : ℂ) by push_cast; ring,
    hr1, hr3, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  have hreal :
      Real.Gamma (ν + 1 / 2) * ((|x| / 2) ^ (1 / 2 - ν) * Real.besselI (ν - 1 / 2) |x|) +
        x / (2 * ν + 1) * Real.Gamma (ν + 3 / 2) *
          ((|x| / 2) ^ (-1 / 2 - ν) * Real.besselI (ν + 1 / 2) |x|) =
      Real.Gamma (ν + 1 / 2) * (2 / |x|) ^ (ν - 1 / 2) *
        (Real.besselI (ν - 1 / 2) |x| +
          (if 0 < x then (1 : ℝ) else -1) * Real.besselI (ν + 1 / 2) |x|) := by
    have hG3 : Real.Gamma (ν + 3 / 2) = (ν + 1 / 2) * Real.Gamma (ν + 1 / 2) := by
      rw [show ν + 3 / 2 = (ν + 1 / 2) + 1 by ring]; exact Real.Gamma_add_one (by linarith)
    have hp_inv : (2 / |x|) ^ (ν - 1 / 2) = (|x| / 2) ^ (1 / 2 - ν) := by
      rw [show 2 / |x| = (|x| / 2)⁻¹ by field_simp, Real.inv_rpow hax2.le,
        ← Real.rpow_neg hax2.le]; congr 1; ring
    have hp_step : (|x| / 2) ^ (-1 / 2 - ν) * (|x| / 2) = (|x| / 2) ^ (1 / 2 - ν) := by
      conv_rhs => rw [show 1 / 2 - ν = (-1 / 2 - ν) + 1 by ring, Real.rpow_add_one hax2.ne']
    have hsgn : x / 2 = (if 0 < x then (1 : ℝ) else -1) * (|x| / 2) := by
      split_ifs with h
      · rw [abs_of_pos h]; ring
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hx)]; ring
    have h2ν : 2 * ν + 1 ≠ 0 := by linarith
    have hfrac : x / (2 * ν + 1) * ((ν + 1 / 2) * Real.Gamma (ν + 1 / 2)) =
        Real.Gamma (ν + 1 / 2) * (x / 2) := by
      calc x / (2 * ν + 1) * ((ν + 1 / 2) * Real.Gamma (ν + 1 / 2))
          = Real.Gamma (ν + 1 / 2) * (x / 2 * ((2 * ν + 1) / (2 * ν + 1))) := by ring
        _ = Real.Gamma (ν + 1 / 2) * (x / 2) := by rw [div_self h2ν, mul_one]
    rw [hG3, hp_inv, ← hp_step, hfrac]
    calc Real.Gamma (ν + 1 / 2) * ((|x| / 2) ^ (-1 / 2 - ν) * (|x| / 2) *
            Real.besselI (ν - 1 / 2) |x|) +
          Real.Gamma (ν + 1 / 2) * (x / 2) *
            ((|x| / 2) ^ (-1 / 2 - ν) * Real.besselI (ν + 1 / 2) |x|)
        = Real.Gamma (ν + 1 / 2) * ((|x| / 2) ^ (-1 / 2 - ν) * (|x| / 2)) *
            Real.besselI (ν - 1 / 2) |x| +
          Real.Gamma (ν + 1 / 2) * (|x| / 2) ^ (-1 / 2 - ν) * (x / 2) *
            Real.besselI (ν + 1 / 2) |x| := by ring
      _ = _ := by rw [hsgn]; ring
  exact_mod_cast hreal

theorem dunklKernel_ofReal_pos_eq_besselI {ν : ℝ} (hν : -1 / 2 < ν) {x : ℝ} (hx : 0 < x) :
    dunklKernel ν (x : ℂ) =
      ((Real.Gamma (ν + 1 / 2) * (2 / x) ^ (ν - 1 / 2) *
        (Real.besselI (ν - 1 / 2) x + Real.besselI (ν + 1 / 2) x) : ℝ) : ℂ) := by
  rw [dunklKernel_ofReal_eq_besselI hν hx.ne', abs_of_pos hx,
    ite_eq_left_iff.mpr fun h ↦ absurd hx h, one_mul]

theorem dunklKernel_ofReal_neg_eq_besselI {ν : ℝ} (hν : -1 / 2 < ν) {x : ℝ} (hx : 0 < x) :
    dunklKernel ν ((-x : ℝ) : ℂ) =
      ((Real.Gamma (ν + 1 / 2) * (2 / x) ^ (ν - 1 / 2) *
        (Real.besselI (ν - 1 / 2) x - Real.besselI (ν + 1 / 2) x) : ℝ) : ℂ) := by
  rw [dunklKernel_ofReal_eq_besselI hν (neg_ne_zero.mpr hx.ne'), abs_neg, abs_of_pos hx,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (neg_nonpos.mpr hx.le))]
  ring_nf

/-- Bridge between `dunklKernel ν (I * x)` and `MeasureTheory.hankelKernel1D` for all `x : ℝ`
and `ν > -1/2`. -/
theorem dunklKernel_I_mul_ofReal_eq_hankelKernel1D {ν : ℝ} (hν : -1 / 2 < ν) (x : ℝ) :
    dunklKernel ν (Complex.I * (x : ℂ)) =
      ((dunklNormConst ν / 2 * MeasureTheory.hankelKernel1D (2 * ν) |x| : ℝ) : ℂ) +
        Complex.I * ((dunklNormConst ν / 2 * x *
          MeasureTheory.hankelKernel1D (2 * ν + 2) |x| : ℝ) : ℂ) := by
  have hsq : (Complex.I * (x : ℂ)) ^ 2 / 4 = ((-((|x| / 2) ^ 2) : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, ← sq_abs x]; push_cast; ring
  have hk1 := MeasureTheory.hankelKernel1D_eq_regularizedHGFun (2 * ν) (abs_nonneg x)
  have hk2 := MeasureTheory.hankelKernel1D_eq_regularizedHGFun (2 * ν + 2) (abs_nonneg x)
  rw [show (2 * ν + 1) / 2 = ν + 1 / 2 by ring,
    show -((2 * ν - 1) / 2) = -(ν - 1 / 2) by ring] at hk1
  rw [show (2 * ν + 2 + 1) / 2 = ν + 3 / 2 by ring,
    show -((2 * ν + 2 - 1) / 2) = -(ν + 1 / 2) by ring] at hk2
  have hreg1 : Complex.regularizedHGFun 0 {((ν + 1 / 2 : ℝ) : ℂ)}
      ((-((|x| / 2) ^ 2) : ℝ) : ℂ) =
      ((2 ^ (ν - 1 / 2) * MeasureTheory.hankelKernel1D (2 * ν) |x| : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, hk1, ← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel,
        Real.rpow_zero, one_mul]
    · rw [Complex.ofReal_im]
      exact Complex.regularizedHGFun_zero_singleton_ofReal_im (ν + 1 / 2) (-((|x| / 2) ^ 2))
  have hreg3 : Complex.regularizedHGFun 0 {((ν + 3 / 2 : ℝ) : ℂ)}
      ((-((|x| / 2) ^ 2) : ℝ) : ℂ) =
      ((2 ^ (ν + 1 / 2) * MeasureTheory.hankelKernel1D (2 * ν + 2) |x| : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, hk2, ← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel,
        Real.rpow_zero, one_mul]
    · rw [Complex.ofReal_im]
      exact Complex.regularizedHGFun_zero_singleton_ofReal_im (ν + 3 / 2) (-((|x| / 2) ^ 2))
  rw [dunklKernel_eq_regularizedHGFun hν, hsq,
    show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    show (ν : ℂ) + 3 / 2 = ((ν + 3 / 2 : ℝ) : ℂ) by push_cast; ring,
    hreg1, hreg3, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  have hG3 : Real.Gamma (ν + 3 / 2) = (ν + 1 / 2) * Real.Gamma (ν + 1 / 2) := by
    rw [show ν + 3 / 2 = (ν + 1 / 2) + 1 by ring]; exact Real.Gamma_add_one (by linarith)
  have h2pow : (2 : ℝ) ^ (ν + 1 / 2) = (2 : ℝ) ^ (ν - 1 / 2) * 2 := by
    rw [← Real.rpow_add_one two_pos.ne']; congr 1; ring
  have hnorm : dunklNormConst ν / 2 = (2 : ℝ) ^ (ν - 1 / 2) * Real.Gamma (ν + 1 / 2) := by
    rw [dunklNormConst_def, h2pow]; ring
  have h2νC : (2 * (ν : ℂ) + 1) ≠ 0 := by exact_mod_cast (by linarith : 2 * ν + 1 ≠ 0)
  have h2powC : (((2 : ℝ) ^ (ν + 1 / 2) : ℝ) : ℂ) = (((2 : ℝ) ^ (ν - 1 / 2) : ℝ) : ℂ) * 2 := by
    exact_mod_cast h2pow
  push_cast [hnorm, hG3]
  rw [h2powC]
  field_simp [h2νC]

theorem dunklKernel_I_mul_ofReal_even_part {ν : ℝ} (hν : -1 / 2 < ν) (x : ℝ) :
    (dunklKernel ν (Complex.I * (x : ℂ)) + dunklKernel ν (-Complex.I * (x : ℂ))) / 2 =
      ((dunklNormConst ν / 2 * MeasureTheory.hankelKernel1D (2 * ν) |x| : ℝ) : ℂ) := by
  have hneg : -Complex.I * (x : ℂ) = Complex.I * ((-x : ℝ) : ℂ) := by push_cast; ring
  rw [hneg, dunklKernel_I_mul_ofReal_eq_hankelKernel1D hν x,
    dunklKernel_I_mul_ofReal_eq_hankelKernel1D hν (-x), abs_neg]
  push_cast; ring

theorem dunklKernel_I_mul_ofReal_odd_part {ν : ℝ} (hν : -1 / 2 < ν) (x : ℝ) :
    (dunklKernel ν (Complex.I * (x : ℂ)) - dunklKernel ν (-Complex.I * (x : ℂ))) / 2 =
      Complex.I * ((dunklNormConst ν / 2 * x *
        MeasureTheory.hankelKernel1D (2 * ν + 2) |x| : ℝ) : ℂ) := by
  have hneg : -Complex.I * (x : ℂ) = Complex.I * ((-x : ℝ) : ℂ) := by push_cast; ring
  rw [hneg, dunklKernel_I_mul_ofReal_eq_hankelKernel1D hν x,
    dunklKernel_I_mul_ofReal_eq_hankelKernel1D hν (-x), abs_neg]
  push_cast; ring

/-- Complex Bessel representation of `E_ν(i x)` for `x ≠ 0` (`\eqref{Ecompl}`). -/
theorem dunklKernel_I_mul_ofReal_eq_besselJ {ν : ℝ} (hν : -1 / 2 < ν) {x : ℝ} (hx : x ≠ 0) :
    dunklKernel ν (Complex.I * (x : ℂ)) =
      ((Real.Gamma (ν + 1 / 2) / (|x| / 2) ^ (ν - 1 / 2) : ℝ) : ℂ) *
        ((Real.besselJ (ν - 1 / 2) |x| : ℂ) +
          Complex.I * ((if 0 < x then (1 : ℝ) else -1 : ℝ) : ℂ) *
            (Real.besselJ (ν + 1 / 2) |x| : ℂ)) := by
  have hax : 0 < |x| := abs_pos.mpr hx
  rw [dunklKernel_I_mul_ofReal_eq_hankelKernel1D hν x,
    MeasureTheory.hankelKernel1D_of_ne_zero (2 * ν) hax.ne',
    MeasureTheory.hankelKernel1D_of_ne_zero (2 * ν + 2) hax.ne',
    show (2 * ν - 1) / 2 = ν - 1 / 2 by ring, show -(2 * ν - 1) / 2 = -(ν - 1 / 2) by ring,
    show (2 * ν + 2 - 1) / 2 = ν + 1 / 2 by ring, show -(2 * ν + 2 - 1) / 2 = -(ν + 1 / 2) by ring]
  have hpow1 : (2 : ℝ) ^ (ν - 1 / 2) * |x| ^ (-(ν - 1 / 2)) = ((|x| / 2) ^ (ν - 1 / 2))⁻¹ := by
    rw [Real.div_rpow hax.le two_pos.le, inv_div, Real.rpow_neg hax.le]; ring
  have hpow2 : x * |x| ^ (-(ν + 1 / 2)) =
      (if 0 < x then (1 : ℝ) else -1) * |x| ^ (-(ν - 1 / 2)) := by
    have hs : x = (if 0 < x then (1 : ℝ) else -1) * |x| := by
      split_ifs with h
      · rw [abs_of_pos h, one_mul]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hx)]; ring
    nth_rw 1 [hs]
    rw [mul_assoc]
    congr 1
    conv_lhs => lhs; rw [← Real.rpow_one |x|]
    rw [← Real.rpow_add hax]
    congr 1; ring
  have hnorm : dunklNormConst ν / 2 = (2 : ℝ) ^ (ν - 1 / 2) * Real.Gamma (ν + 1 / 2) := by
    rw [dunklNormConst_def, show ν + 1 / 2 = (ν - 1 / 2) + 1 by ring,
      Real.rpow_add_one two_pos.ne']; ring
  have h1 : dunklNormConst ν / 2 * (|x| ^ (-(ν - 1 / 2)) * Real.besselJ (ν - 1 / 2) |x|) =
      Real.Gamma (ν + 1 / 2) / (|x| / 2) ^ (ν - 1 / 2) * Real.besselJ (ν - 1 / 2) |x| := by
    rw [hnorm, div_eq_mul_inv (Real.Gamma (ν + 1 / 2)) ((|x| / 2) ^ (ν - 1 / 2)), ← hpow1]; ring
  have h2 : dunklNormConst ν / 2 * x * (|x| ^ (-(ν + 1 / 2)) * Real.besselJ (ν + 1 / 2) |x|) =
      Real.Gamma (ν + 1 / 2) / (|x| / 2) ^ (ν - 1 / 2) * (if 0 < x then (1 : ℝ) else -1) *
        Real.besselJ (ν + 1 / 2) |x| := by
    rw [hnorm, div_eq_mul_inv (Real.Gamma (ν + 1 / 2)) ((|x| / 2) ^ (ν - 1 / 2)), ← hpow1]
    calc (2 : ℝ) ^ (ν - 1 / 2) * Real.Gamma (ν + 1 / 2) * x *
          (|x| ^ (-(ν + 1 / 2)) * Real.besselJ (ν + 1 / 2) |x|)
        = Real.Gamma (ν + 1 / 2) * (2 : ℝ) ^ (ν - 1 / 2) * (x * |x| ^ (-(ν + 1 / 2))) *
            Real.besselJ (ν + 1 / 2) |x| := by ring
      _ = _ := by rw [hpow2]; ring
  rw [h1, h2]; push_cast; ring

end Papers.arxiv_2312_12895

end
