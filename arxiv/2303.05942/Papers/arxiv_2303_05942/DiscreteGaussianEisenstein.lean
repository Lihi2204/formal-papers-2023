module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paavo Salminen, Christophe Vignat,
   "Probabilistic aspects of Jacobi theta functions", arXiv:2303.05942,
   https://arxiv.org/abs/2303.05942, DOI: https://doi.org/10.7146/math.scand.a-148416. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05942.DiscreteGaussianCumulants
public import Papers.arxiv_2303_05942.MittagLeffler

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Eisenstein Double-Series Representations of Discrete Gaussian Theta Cumulants

Formalization of the Eisenstein series representations (`main.tex:1071-1080`) of the even-order
cumulants $\kappa_{2n}(\theta_2(c))$ and $\kappa_{2n}(\theta_3(c))$ from Section 7.1 of Salminen
and Vignat (`arXiv:2303.05942v1`), together with the weight-2 ($n = 1$) unconditional vs. iterated
convergence audit:

1. Partial-fraction row evaluation via the Mittag-Leffler series of $\tanh$: for every $n \ge 1$
   and $a_0 \in \mathbb{R}$, the inner lattice sum over $n_1 \in \mathbb{Z}$ equals the
   $(2n - 1)$-st derivative of $(\pi / 4) \tanh(\pi a / 2)$ at $a_0$, yielding $-E_{2n-1}(0) / 2$
   at $a_0 = 0$ and the alternating exponential series at $a_0 > 0$.
2. Iterated Eisenstein representations (`cumulants_theta_2_Eisenstein_iterated` and
   `cumulants_theta_3_Eisenstein_iterated`) valid for all $n \ge 1$, including $n = 1$ (weight $2$).
3. Unconditional $\mathbb{Z} \times \mathbb{Z}$ summability (`summable_theta2_eisenstein` and
   `summable_theta3_eisenstein`) and unconditional `tsum` identities
   (`cumulants_theta_2_Eisenstein` and `cumulants_theta_3_Eisenstein`) for all $n \ge 2$.
4. Sharpness counterexamples (`not_summable_theta2_eisenstein_one` and
   `not_summable_theta3_eisenstein_one`) proving that at $n = 1$ (weight $2$), neither double
   series is unconditionally summable on $\mathbb{Z} \times \mathbb{Z}$.
-/

public section

noncomputable section

open Complex Real Filter Topology MeasureTheory ProbabilityTheory Set Finset
open scoped Real ENNReal NNReal

namespace Papers.arxiv_2303_05942

/-! ### 1. Inner Lattice Row Evaluation via Hyperbolic Partial Fractions -/

private lemma summable_odd_shift_inv_pow {k : ℕ} (hk : 2 ≤ k) (a : ℝ) :
    Summable fun n₁ : ℤ ↦ ‖(1 : ℂ) / ((2 * (n₁ : ℂ) - 1) + Complex.I * (a : ℂ)) ^ k‖ := by
  have hnorm_ge : ∀ n₁ : ℤ, |2 * (n₁ : ℝ) - 1| ≤
      ‖(2 * (n₁ : ℂ) - 1) + Complex.I * (a : ℂ)‖ := fun n₁ ↦ by
    have hre : ((2 * (n₁ : ℂ) - 1) + Complex.I * (a : ℂ)).re = 2 * (n₁ : ℝ) - 1 := by simp
    rw [← hre]
    exact Complex.abs_re_le_norm _
  have habs_ge_one : ∀ n₁ : ℤ, 1 ≤ |2 * (n₁ : ℝ) - 1| := fun n₁ ↦ by
    have hne : (2 * n₁ - 1 : ℤ) ≠ 0 := by omega
    have h1 : (1 : ℤ) ≤ |2 * n₁ - 1| := Int.one_le_abs hne
    exact_mod_cast h1
  have hnat : Summable fun m : ℕ ↦ (1 : ℝ) / (2 * (m : ℝ) + 1) ^ 2 := by
    have hp : Summable fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2 := by
      have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
      rw [← summable_nat_add_iff 1] at h
      simpa [one_div] using h
    refine hp.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  have h1 : Summable fun m : ℕ ↦
      ‖(1 : ℂ) / ((2 * ((m : ℤ) : ℂ) - 1) + Complex.I * (a : ℂ)) ^ k‖ := by
    refine (summable_nat_add_iff 1).mp
      ((hnat.comp_injective (by intro x y h; omega)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
    rw [norm_div, norm_one, norm_pow]
    have hge1 : 1 ≤ ‖(2 * (((m + 1 : ℕ) : ℤ) : ℂ) - 1) + Complex.I * (a : ℂ)‖ :=
      (habs_ge_one ((m + 1 : ℕ) : ℤ)).trans (hnorm_ge ((m + 1 : ℕ) : ℤ))
    have hge_odd : 2 * (m : ℝ) + 1 ≤
        ‖(2 * (((m + 1 : ℕ) : ℤ) : ℂ) - 1) + Complex.I * (a : ℂ)‖ := by
      have hid : |2 * (((m + 1 : ℕ) : ℤ) : ℝ) - 1| = 2 * (m : ℝ) + 1 := by
        rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one,
          show 2 * ((m : ℝ) + 1) - 1 = 2 * (m : ℝ) + 1 by ring, abs_of_pos (by positivity)]
      exact hid ▸ hnorm_ge ((m + 1 : ℕ) : ℤ)
    have hpow_ge : (2 * (m : ℝ) + 1) ^ 2 ≤
        ‖(2 * (((m + 1 : ℕ) : ℤ) : ℂ) - 1) + Complex.I * (a : ℂ)‖ ^ k :=
      (pow_le_pow_left₀ (by positivity) hge_odd 2).trans (pow_le_pow_right₀ hge1 hk)
    exact one_div_le_one_div_of_le (by positivity) hpow_ge
  have h2 : Summable fun m : ℕ ↦
      ‖(1 : ℂ) / ((2 * ((-(m + 1 : ℤ) : ℤ) : ℂ) - 1) + Complex.I * (a : ℂ)) ^ k‖ := by
    refine (hnat.comp_injective Nat.succ_injective).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [norm_div, norm_one, norm_pow]
    have hge1 : 1 ≤ ‖(2 * ((-(m + 1 : ℤ) : ℤ) : ℂ) - 1) + Complex.I * (a : ℂ)‖ :=
      (habs_ge_one (-(m + 1 : ℤ))).trans (hnorm_ge (-(m + 1 : ℤ)))
    have hge_odd : 2 * ((m + 1 : ℕ) : ℝ) + 1 ≤
        ‖(2 * ((-(m + 1 : ℤ) : ℤ) : ℂ) - 1) + Complex.I * (a : ℂ)‖ := by
      have hid : |2 * ((-(m + 1 : ℤ) : ℤ) : ℝ) - 1| = 2 * ((m + 1 : ℕ) : ℝ) + 1 := by
        push_cast
        rw [show 2 * -((m : ℝ) + 1) - 1 = -(2 * ((m : ℝ) + 1) + 1) by ring, abs_neg,
          abs_of_pos (by positivity)]
      exact hid ▸ hnorm_ge (-(m + 1 : ℤ))
    have hpow_ge : (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
        ‖(2 * ((-(m + 1 : ℤ) : ℤ) : ℂ) - 1) + Complex.I * (a : ℂ)‖ ^ k :=
      (pow_le_pow_left₀ (by positivity) hge_odd 2).trans (pow_le_pow_right₀ hge1 hk)
    exact one_div_le_one_div_of_le (by positivity) hpow_ge
  exact Summable.of_nat_of_neg_add_one h1 h2

private lemma tsum_odd_shift_even_eq_pair {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    (∑' n₁ : ℤ, (1 : ℂ) / ((2 * (n₁ : ℂ) - 1) + Complex.I * (a : ℂ)) ^ (2 * n)) =
      ∑' k : ℕ,
        ((1 : ℂ) / ((2 * (k : ℂ) + 1) + Complex.I * (a : ℂ)) ^ (2 * n) +
          (1 : ℂ) / (-(2 * (k : ℂ) + 1) + Complex.I * (a : ℂ)) ^ (2 * n)) := by
  let f : ℤ → ℂ := fun n₁ ↦ (1 : ℂ) / ((2 * (n₁ : ℂ) - 1) + Complex.I * (a : ℂ)) ^ (2 * n)
  have hs : Summable f := Summable.of_norm (summable_odd_shift_inv_pow (by omega : 2 ≤ 2 * n) a)
  have hs_nat : Summable fun m : ℕ ↦ f (m : ℤ) :=
    hs.comp_injective Nat.cast_injective
  have hs_pos : Summable fun k : ℕ ↦
      (1 : ℂ) / ((2 * (k : ℂ) + 1) + Complex.I * (a : ℂ)) ^ (2 * n) :=
    (hs_nat.comp_injective Nat.succ_injective).congr fun k ↦ by
      dsimp only [f, Function.comp_apply]; congr 2; push_cast; ring
  have hs_neg0 : Summable fun k : ℕ ↦ f (-((k : ℤ) + 1)) :=
    hs.comp_injective fun x y h ↦ by omega
  have hs_neg : Summable fun k : ℕ ↦
      (1 : ℂ) / (-(2 * (k : ℂ) + 1) + Complex.I * (a : ℂ)) ^ (2 * n) :=
    (hs.comp_injective (neg_injective.comp Nat.cast_injective)).congr fun k ↦ by
      dsimp only [f, Function.comp_apply]; congr 2; push_cast; ring
  change (∑' n₁ : ℤ, f n₁) = _
  rw [tsum_of_nat_of_neg_add_one hs_nat hs_neg0, hs_nat.tsum_eq_zero_add]
  have hpos_eq : (∑' k : ℕ, f ((k + 1 : ℕ) : ℤ)) =
      ∑' k : ℕ, (1 : ℂ) / ((2 * (k : ℂ) + 1) + Complex.I * (a : ℂ)) ^ (2 * n) :=
    tsum_congr fun k ↦ by dsimp only [f]; congr 2; push_cast; ring
  have hneg_all : f ((0 : ℕ) : ℤ) + (∑' k : ℕ, f (-((k : ℤ) + 1))) =
      ∑' k : ℕ, (1 : ℂ) / (-(2 * (k : ℂ) + 1) + Complex.I * (a : ℂ)) ^ (2 * n) := by
    rw [hs_neg.tsum_eq_zero_add]
    congr 1
    · simp [f]
    · exact tsum_congr fun k ↦ by dsimp only [f]; congr 2; push_cast; ring
  rw [hpos_eq, hs_pos.tsum_add hs_neg, ← hneg_all]
  ring

private lemma tsum_odd_shift_even_neg (n : ℕ) (a₀ : ℝ) :
    (∑' n₁ : ℤ, (1 : ℂ) / ((2 * (n₁ : ℂ) - 1) + Complex.I * ((-a₀ : ℝ) : ℂ)) ^ (2 * n)) =
      ∑' n₁ : ℤ, (1 : ℂ) / ((2 * (n₁ : ℂ) - 1) + Complex.I * (a₀ : ℂ)) ^ (2 * n) := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun n₁ ↦ 1 - n₁
      invFun := fun n₁ ↦ 1 - n₁
      left_inv := fun n₁ ↦ by dsimp; omega
      right_inv := fun n₁ ↦ by dsimp; omega }
  rw [← e.tsum_eq]
  refine tsum_congr fun n₁ ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  have hneg : (2 * ((1 - n₁ : ℤ) : ℂ) - 1) + Complex.I * ((-a₀ : ℝ) : ℂ) =
      -((2 * (n₁ : ℂ) - 1) + Complex.I * (a₀ : ℂ)) := by
    push_cast; ring
  rw [hneg, pow_mul (-((2 * (n₁ : ℂ) - 1) + Complex.I * (a₀ : ℂ))) 2 n, neg_sq, ← pow_mul]

private lemma eisenstein_row_eq_iteratedDeriv_tanh {n : ℕ} (hn : 1 ≤ n) (a₀ : ℝ) :
    (((-1 : ℂ) ^ (n + 1) / 2) * ((2 * n - 1).factorial : ℂ)) *
        (∑' n₁ : ℤ, (1 : ℂ) / ((2 * (n₁ : ℂ) - 1) + Complex.I * (a₀ : ℂ)) ^ (2 * n)) =
      ((iteratedDeriv (2 * n - 1) (fun a : ℝ ↦ (Real.pi / 4) * Real.tanh (Real.pi * a / 2)) a₀ :
        ℝ) : ℂ) := by
  let T : ℝ → ℝ := fun a ↦ (Real.pi / 4) * Real.tanh (Real.pi * a / 2)
  have hT_ml : ∀ a : ℝ, T a = ∑' k : ℕ, a / (a ^ 2 + (2 * (k : ℝ) + 1) ^ 2) := fun a ↦ by
    dsimp only [T]
    rw [mittagLeffler_tanh_via_KBM (Real.pi * a / 2), ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hd1 : 4 * (Real.pi * a / 2) ^ 2 + (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 ≠ 0 := by
      positivity
    have hd2 : a ^ 2 + (2 * (k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hd1, hd2]; ring
  let pairCoeff : ℕ → ℕ → ℝ := fun k j ↦
    if j = 0 then a₀ / (a₀ ^ 2 + (2 * (k : ℝ) + 1) ^ 2)
    else Complex.re ((Complex.I / 2) * (-Complex.I) ^ j *
      ((1 : ℂ) / ((2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ)) ^ (j + 1) +
        (1 : ℂ) / (-(2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ)) ^ (j + 1)))
  have hrow_pow : ∀ k : ℕ, ∀ y : ℝ, |y| < 1 / 2 →
      HasSum (fun j : ℕ ↦ pairCoeff k j * y ^ j)
        ((a₀ + y) / ((a₀ + y) ^ 2 + (2 * (k : ℝ) + 1) ^ 2)) := fun k y hy ↦ by
    set w1 : ℂ := (2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ)
    set w2 : ℂ := -(2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ)
    have hw1_ge : 1 ≤ ‖w1‖ := by
      have hre : w1.re = 2 * (k : ℝ) + 1 := by simp [w1]
      have h := Complex.re_le_norm w1
      rw [hre] at h
      linarith
    have hw2_ge : 1 ≤ ‖w2‖ := by
      have hre : (-w2).re = 2 * (k : ℝ) + 1 := by simp [w2]
      have h := Complex.re_le_norm (-w2)
      rw [norm_neg, hre] at h
      linarith
    have hr1 : ‖-Complex.I * (y : ℂ) / w1‖ < 1 := by
      rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact (div_le_self (abs_nonneg y) hw1_ge).trans_lt (by linarith)
    have hr2 : ‖-Complex.I * (y : ℂ) / w2‖ < 1 := by
      rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact (div_le_self (abs_nonneg y) hw2_ge).trans_lt (by linarith)
    have hw1_ne : w1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hw2_ne : w2 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hg1 : HasSum (fun j : ℕ ↦ ((-Complex.I) ^ j * (1 / w1 ^ (j + 1))) * (y : ℂ) ^ j)
        (((1 : ℂ) / w1) * (1 - -Complex.I * (y : ℂ) / w1)⁻¹) :=
      ((hasSum_geometric_of_norm_lt_one hr1).mul_left ((1 : ℂ) / w1)).congr_fun fun j ↦ by
        rw [div_pow, mul_pow, pow_succ w1 j]
        field_simp [hw1_ne]
    have hg2 : HasSum (fun j : ℕ ↦ ((-Complex.I) ^ j * (1 / w2 ^ (j + 1))) * (y : ℂ) ^ j)
        (((1 : ℂ) / w2) * (1 - -Complex.I * (y : ℂ) / w2)⁻¹) :=
      ((hasSum_geometric_of_norm_lt_one hr2).mul_left ((1 : ℂ) / w2)).congr_fun fun j ↦ by
        rw [div_pow, mul_pow, pow_succ w2 j]
        field_simp [hw2_ne]
    have hsum_c := (hg1.add hg2).mul_left (Complex.I / 2)
    have hre_sum := Complex.reCLM.hasSum hsum_c
    have hval : Complex.reCLM ((Complex.I / 2) *
        ((1 / w1) * (1 - -Complex.I * (y : ℂ) / w1)⁻¹ +
          (1 / w2) * (1 - -Complex.I * (y : ℂ) / w2)⁻¹)) =
        (a₀ + y) / ((a₀ + y) ^ 2 + (2 * (k : ℝ) + 1) ^ 2) := by
      have hw1y : w1 + Complex.I * (y : ℂ) ≠ 0 := by
        intro h
        have hre0 : (w1 + Complex.I * (y : ℂ)).re = 0 := by rw [h]; simp
        simp [w1] at hre0; linarith
      have hw2y : w2 + Complex.I * (y : ℂ) ≠ 0 := by
        intro h
        have hre0 : (w2 + Complex.I * (y : ℂ)).re = 0 := by rw [h]; simp
        simp [w2] at hre0; linarith
      have hid1 : (1 / w1) * (1 - -Complex.I * (y : ℂ) / w1)⁻¹ =
          1 / (w1 + Complex.I * (y : ℂ)) := by
        have h1 : 1 - -Complex.I * (y : ℂ) / w1 = (w1 + Complex.I * (y : ℂ)) / w1 := by
          field_simp [hw1_ne]; ring
        rw [h1, inv_div]; field_simp [hw1_ne, hw1y]
      have hid2 : (1 / w2) * (1 - -Complex.I * (y : ℂ) / w2)⁻¹ =
          1 / (w2 + Complex.I * (y : ℂ)) := by
        have h2 : 1 - -Complex.I * (y : ℂ) / w2 = (w2 + Complex.I * (y : ℂ)) / w2 := by
          field_simp [hw2_ne]; ring
        rw [h2, inv_div]; field_simp [hw2_ne, hw2y]
      have htot : (Complex.I / 2) * (1 / (w1 + Complex.I * (y : ℂ)) +
          1 / (w2 + Complex.I * (y : ℂ))) =
          (((a₀ + y) / ((a₀ + y) ^ 2 + (2 * (k : ℝ) + 1) ^ 2) : ℝ) : ℂ) := by
        set D : ℝ := (a₀ + y) ^ 2 + (2 * (k : ℝ) + 1) ^ 2
        have hd_real : D ≠ 0 := by dsimp only [D]; positivity
        have hd_c : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_real
        have hprod_den : (w1 + Complex.I * (y : ℂ)) * (w2 + Complex.I * (y : ℂ)) = -(D : ℂ) := by
          dsimp only [w1, w2, D]; push_cast; ring_nf; rw [Complex.I_sq]; ring
        have hsum_den : (w2 + Complex.I * (y : ℂ)) + (w1 + Complex.I * (y : ℂ)) =
            2 * Complex.I * ((a₀ : ℂ) + (y : ℂ)) := by dsimp [w1, w2]; ring
        rw [div_add_div _ _ hw1y hw2y, one_mul, mul_one, hprod_den, hsum_den,
          Complex.ofReal_div, Complex.ofReal_add a₀ y]
        field_simp [hd_c]; ring_nf; rw [Complex.I_sq]; ring
      rw [hid1, hid2, htot, Complex.reCLM_apply, Complex.ofReal_re]
    rw [hval] at hre_sum
    refine hre_sum.congr_fun fun j ↦ ?_
    rw [Complex.reCLM_apply]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [pairCoeff, ↓reduceIte, pow_zero, zero_add, pow_one, mul_one, one_mul]
      have htot0 : (Complex.I / 2) * (1 / w1 + 1 / w2) =
          (((a₀ / (a₀ ^ 2 + (2 * (k : ℝ) + 1) ^ 2) : ℝ)) : ℂ) := by
        set D0 : ℝ := a₀ ^ 2 + (2 * (k : ℝ) + 1) ^ 2
        have hd_c : (D0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp only [D0]; positivity)
        have hprod_den : w1 * w2 = -(D0 : ℂ) := by
          dsimp only [w1, w2, D0]; push_cast; ring_nf; rw [Complex.I_sq]; ring
        have hsum_den : w2 + w1 = 2 * Complex.I * (a₀ : ℂ) := by dsimp [w1, w2]; ring
        rw [div_add_div _ _ hw1_ne hw2_ne, one_mul, mul_one, hprod_den, hsum_den,
          Complex.ofReal_div]
        field_simp [hd_c]; ring_nf; rw [Complex.I_sq]; ring
      rw [htot0, Complex.ofReal_re]
    · simp only [pairCoeff, hj0, ↓reduceIte]
      have hmul_re : ∀ (z : ℂ) (r : ℝ), (z * (r : ℂ)).re = z.re * r := fun z r ↦ by
        simp [Complex.mul_re]
      rw [show (Complex.I / 2) * (((-Complex.I) ^ j * (1 / w1 ^ (j + 1))) * (y : ℂ) ^ j +
            ((-Complex.I) ^ j * (1 / w2 ^ (j + 1))) * (y : ℂ) ^ j) =
          ((Complex.I / 2) * (-Complex.I) ^ j *
            (1 / w1 ^ (j + 1) + 1 / w2 ^ (j + 1))) * (y : ℂ) ^ j by ring,
        ← Complex.ofReal_pow, hmul_re]
  have hk_inv2 : Summable fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ 2 := by
    have hp : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
      have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
      rw [← summable_nat_add_iff 1] at h
      exact h.congr fun _ ↦ by push_cast; rw [one_div]
    exact hp.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦
      one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have hcoeff_bd : ∀ k j : ℕ, |pairCoeff k j| ≤ (1 + |a₀|) * (1 / (2 * (k : ℝ) + 1) ^ 2) :=
    fun k j ↦ by
      rcases eq_or_ne j 0 with rfl | hj0
      · simp only [pairCoeff, ↓reduceIte]
        rw [abs_div, abs_of_pos (by positivity : 0 < a₀ ^ 2 + (2 * (k : ℝ) + 1) ^ 2)]
        have hd : (2 * (k : ℝ) + 1) ^ 2 ≤ a₀ ^ 2 + (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
        have h1 : |a₀| ≤ 1 + |a₀| := by linarith
        calc |a₀| / (a₀ ^ 2 + (2 * (k : ℝ) + 1) ^ 2)
            ≤ (1 + |a₀|) / (2 * (k : ℝ) + 1) ^ 2 :=
              div_le_div₀ (by positivity) h1 (by positivity) hd
          _ = (1 + |a₀|) * (1 / (2 * (k : ℝ) + 1) ^ 2) := by ring
      · simp only [pairCoeff, hj0, ↓reduceIte]
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, norm_pow, norm_neg,
          Complex.norm_I, one_pow, mul_one]
        have hw1_ge : 2 * (k : ℝ) + 1 ≤ ‖(2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ)‖ := by
          simpa using Complex.re_le_norm ((2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ))
        have hw2_ge : 2 * (k : ℝ) + 1 ≤ ‖-(2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ)‖ := by
          have h := Complex.re_le_norm (-(-(2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ)))
          rw [norm_neg] at h; simpa using h
        have hj2 : 2 ≤ j + 1 := by omega
        have hb1 : ‖(1 : ℂ) / ((2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ)) ^ (j + 1)‖ ≤
            1 / (2 * (k : ℝ) + 1) ^ 2 := by
          rw [norm_div, norm_one, norm_pow]
          exact one_div_le_one_div_of_le (by positivity)
            ((pow_le_pow_left₀ (by positivity) hw1_ge 2).trans
              (pow_le_pow_right₀ (by linarith) hj2))
        have hb2 : ‖(1 : ℂ) / (-(2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ)) ^ (j + 1)‖ ≤
            1 / (2 * (k : ℝ) + 1) ^ 2 := by
          rw [norm_div, norm_one, norm_pow]
          exact one_div_le_one_div_of_le (by positivity)
            ((pow_le_pow_left₀ (by positivity) hw2_ge 2).trans
              (pow_le_pow_right₀ (by linarith) hj2))
        have htri := (norm_add_le _ _).trans (add_le_add hb1 hb2)
        have hle1 : (1 / 2 : ℝ) *
            ‖(1 : ℂ) / ((2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ)) ^ (j + 1) +
              (1 : ℂ) / (-(2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ)) ^ (j + 1)‖ ≤
            1 / (2 * (k : ℝ) + 1) ^ 2 := by linarith
        exact hle1.trans (le_mul_of_one_le_left (by positivity) (by linarith [abs_nonneg a₀]))
  have hT_pow : ∀ y : ℝ, |y| < 1 / 2 →
      HasSum (fun j : ℕ ↦ (∑' k : ℕ, pairCoeff k j) * y ^ j) (T (a₀ + y)) := fun y hy ↦ by
    rw [hT_ml (a₀ + y)]
    have hdom : Summable (Function.uncurry fun k j : ℕ ↦ ‖pairCoeff k j * y ^ j‖) := by
      have hy_sum : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine ((summable_mul_of_summable_norm
        (f := fun k : ℕ ↦ (1 + |a₀|) * (1 / (2 * (k : ℝ) + 1) ^ 2))
        (g := fun j : ℕ ↦ (1 / 2 : ℝ) ^ j)
        ((hk_inv2.mul_left (1 + |a₀|)).congr fun _ ↦
          (Real.norm_of_nonneg (by positivity)).symm)
        (hy_sum.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm))).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun ⟨k, j⟩ ↦ ?_
      dsimp only [Function.uncurry_apply_pair]
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul (hcoeff_bd k j) (pow_le_pow_left₀ (abs_nonneg y) hy.le j)
        (by positivity) (by positivity)
    have hprod := Summable.of_norm hdom
    have hswap : (∑' k : ℕ, (a₀ + y) / ((a₀ + y) ^ 2 + (2 * (k : ℝ) + 1) ^ 2)) =
        ∑' j : ℕ, ∑' k : ℕ, pairCoeff k j * y ^ j := by
      simp_rw [← (hrow_pow _ y hy).tsum_eq]
      exact hprod.tsum_comm.symm
    rw [hswap]
    exact (summable_tsum_snd_of_summable_norm hdom).hasSum.congr_fun fun j ↦ (tsum_mul_right).symm
  have hderiv := iteratedDeriv_of_hasSum_pow (by norm_num : (0 : ℝ) < 1 / 2) hT_pow (2 * n - 1)
  have hpow_I : (Complex.I / 2) * (-Complex.I) ^ (2 * n - 1) = (-1 : ℂ) ^ (n + 1) / 2 := by
    have h1 : 2 * n - 1 + 1 = 2 * n := by omega
    calc (Complex.I / 2) * (-Complex.I) ^ (2 * n - 1)
        = -(1 / 2 : ℂ) * (-Complex.I) ^ (2 * n - 1 + 1) := by rw [pow_succ]; ring
      _ = -(1 / 2 : ℂ) * ((-Complex.I) ^ 2) ^ n := by rw [h1, pow_mul]
      _ = (-1 : ℂ) ^ (n + 1) / 2 := by rw [neg_sq, Complex.I_sq, pow_succ]; ring
  have hpair_real : ∀ k : ℕ,
      (1 : ℂ) / ((2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ)) ^ (2 * n) +
        (1 : ℂ) / (-(2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ)) ^ (2 * n) =
        (((Complex.re ((1 : ℂ) / ((2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ)) ^ (2 * n) +
          (1 : ℂ) / (-(2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ)) ^ (2 * n)) : ℝ)) : ℂ) :=
    fun k ↦ by
      set z : ℂ := (2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ)
      have hconj : -(2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ) = -starRingEnd ℂ z := by
        dsimp [z]; simp [Complex.ext_iff]
      have hpow_neg : (-starRingEnd ℂ z) ^ (2 * n) = starRingEnd ℂ (z ^ (2 * n)) := by
        rw [pow_mul (-starRingEnd ℂ z), neg_sq, ← pow_mul, map_pow]
      set w : ℂ := (1 : ℂ) / z ^ (2 * n)
      have hw_conj : (1 : ℂ) / (-starRingEnd ℂ z) ^ (2 * n) = starRingEnd ℂ w := by
        rw [hpow_neg]; dsimp only [w]; simp
      rw [hconj, hw_conj]
      apply Complex.ext <;> simp
  have h2n1_pos : 2 * n - 1 ≠ 0 := by omega
  have h1n : 2 * n - 1 + 1 = 2 * n := by omega
  have hcoeff_eq : ∀ k : ℕ, (pairCoeff k (2 * n - 1) : ℂ) =
      ((-1 : ℂ) ^ (n + 1) / 2) *
        ((1 : ℂ) / ((2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ)) ^ (2 * n) +
          (1 : ℂ) / (-(2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ)) ^ (2 * n)) := fun k ↦ by
    dsimp only [pairCoeff]
    simp only [h2n1_pos, ↓reduceIte, h1n, hpow_I]
    set P : ℂ := (1 : ℂ) / ((2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ)) ^ (2 * n) +
      (1 : ℂ) / (-(2 * (k : ℂ) + 1) + Complex.I * (a₀ : ℂ)) ^ (2 * n)
    have hP : P = ((P.re : ℝ) : ℂ) := hpair_real k
    have hsign_real : (-1 : ℂ) ^ (n + 1) / 2 = (((-1 : ℝ) ^ (n + 1) / 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hP, hsign_real, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hderiv, tsum_odd_shift_even_eq_pair hn a₀, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_tsum]
  simp_rw [hcoeff_eq, tsum_mul_left]
  ring

private lemma eisenstein_row_eval_zero {n : ℕ} (hn : 1 ≤ n) :
    (((-1 : ℂ) ^ (n + 1) / (Real.pi : ℂ) ^ (2 * n)) * ((2 * n - 1).factorial : ℂ)) *
        (∑' n₁ : ℤ, (1 : ℂ) / ((2 * (n₁ : ℂ) - 1) + Complex.I * (0 : ℂ)) ^ (2 * n)) =
      ((-(1 / 2) * eulerFun (2 * n - 1) 0 : ℝ) : ℂ) := by
  let T : ℝ → ℝ := fun a ↦ (Real.pi / 4) * Real.tanh (Real.pi * a / 2)
  have hT_euler : ∀ y : ℝ, |y| < 1 →
      HasSum (fun j : ℕ ↦
        (if j = 0 then (0 : ℝ)
         else -((Real.pi / 4) * eulerFun j 0 * Real.pi ^ j / (j.factorial : ℝ))) * y ^ j)
        (T (0 + y)) := fun y hy ↦ by
    rw [zero_add]
    have hy_pi : |Real.pi * y| < Real.pi := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      exact mul_lt_of_lt_one_right Real.pi_pos hy
    have hs := (hasSum_eulerFun_mul_pow_div_factorial 0 hy_pi).mul_left (-(Real.pi / 4))
    have hc0 : HasSum (fun j : ℕ ↦ if j = 0 then (Real.pi / 4 : ℝ) else 0) (Real.pi / 4) :=
      hasSum_ite_eq 0 (Real.pi / 4)
    have hcomb := hc0.add hs
    have htanh : (Real.pi / 4) + -(Real.pi / 4) * (2 / (Real.exp (Real.pi * y) + 1) *
        Real.exp (0 * (Real.pi * y))) = T y := by
      dsimp only [T]
      set E : ℝ := Real.exp (Real.pi * y / 2)
      have hE : 0 < E := Real.exp_pos _
      have hE2 : Real.exp (Real.pi * y) = E ^ 2 := by
        dsimp only [E]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hEn : Real.exp (-(Real.pi * y / 2)) = E⁻¹ := Real.exp_neg _
      rw [zero_mul, Real.exp_zero, mul_one, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
        hE2, hEn]
      have hd1 : E ^ 2 + 1 ≠ 0 := by positivity
      have hd2 : E + E⁻¹ ≠ 0 := by positivity
      field_simp [hE.ne', hd1, hd2]; ring
    rw [htanh] at hcomb
    refine hcomb.congr_fun fun j ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [eulerFun_zero]
    · simp only [hj0, ↓reduceIte, zero_add, mul_pow]
      ring
  have hd := iteratedDeriv_of_hasSum_pow one_pos hT_euler (2 * n - 1)
  have h2n1_ne : 2 * n - 1 ≠ 0 := by omega
  simp only [h2n1_ne, ↓reduceIte] at hd
  have hd_simp : iteratedDeriv (2 * n - 1) T 0 =
      -(Real.pi ^ (2 * n) / 4) * eulerFun (2 * n - 1) 0 := by
    rw [hd]
    have hfac_ne : ((2 * n - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp : Real.pi / 4 * eulerFun (2 * n - 1) 0 * Real.pi ^ (2 * n - 1) =
        Real.pi ^ (2 * n) / 4 * eulerFun (2 * n - 1) 0 := by
      have h1 : Real.pi * Real.pi ^ (2 * n - 1) = Real.pi ^ (2 * n) := by
        rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega]
      calc Real.pi / 4 * eulerFun (2 * n - 1) 0 * Real.pi ^ (2 * n - 1)
          = (Real.pi * Real.pi ^ (2 * n - 1)) / 4 * eulerFun (2 * n - 1) 0 := by ring
        _ = Real.pi ^ (2 * n) / 4 * eulerFun (2 * n - 1) 0 := by rw [h1]
    rw [hp]; field_simp [hfac_ne]
  have hrow := eisenstein_row_eq_iteratedDeriv_tanh hn 0
  change _ = ((iteratedDeriv (2 * n - 1) T 0 : ℝ) : ℂ) at hrow
  rw [hd_simp] at hrow
  have hpi_ne : (Real.pi : ℂ) ^ (2 * n) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  calc (((-1 : ℂ) ^ (n + 1) / (Real.pi : ℂ) ^ (2 * n)) * ((2 * n - 1).factorial : ℂ)) *
        (∑' n₁ : ℤ, (1 : ℂ) / ((2 * (n₁ : ℂ) - 1) + Complex.I * (0 : ℂ)) ^ (2 * n))
      = (2 / (Real.pi : ℂ) ^ (2 * n)) *
          (((((-1 : ℂ) ^ (n + 1) / 2) * ((2 * n - 1).factorial : ℂ)) *
            ∑' n₁ : ℤ, (1 : ℂ) / ((2 * (n₁ : ℂ) - 1) + Complex.I * (0 : ℂ)) ^ (2 * n))) := by
          field_simp [hpi_ne]
    _ = (2 / (Real.pi : ℂ) ^ (2 * n)) *
          ((-(Real.pi ^ (2 * n) / 4) * eulerFun (2 * n - 1) 0 : ℝ) : ℂ) := by
          rw [Complex.ofReal_zero] at hrow; rw [hrow]
    _ = ((-(1 / 2) * eulerFun (2 * n - 1) 0 : ℝ) : ℂ) := by
          push_cast; field_simp [hpi_ne]; ring

private lemma eisenstein_row_eval_pos {n : ℕ} (hn : 1 ≤ n) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    (((-1 : ℂ) ^ (n + 1) / (Real.pi : ℂ) ^ (2 * n)) * ((2 * n - 1).factorial : ℂ)) *
        (∑' n₁ : ℤ, (1 : ℂ) / ((2 * (n₁ : ℂ) - 1) + Complex.I * (a₀ : ℂ)) ^ (2 * n)) =
      ((∑' m : ℕ, (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) *
        Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * a₀)) : ℝ) : ℂ) := by
  let T : ℝ → ℝ := fun a ↦ (Real.pi / 4) * Real.tanh (Real.pi * a / 2)
  have htanh_pos : ∀ b : ℝ, 0 < b →
      T b = (Real.pi / 4) +
        (Real.pi / 2) * ∑' m : ℕ, (-1 : ℝ) ^ (m + 1) *
          Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * b)) := fun b hb ↦ by
    dsimp only [T]
    have hr_lt : Real.exp (-Real.pi * b) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hnorm_lt : ‖-Real.exp (-Real.pi * b)‖ < 1 := by
      rw [norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le]; exact hr_lt
    have hgeom := hasSum_geometric_of_norm_lt_one hnorm_lt
    have h1 := (hgeom.mul_left (-Real.exp (-Real.pi * b))).tsum_eq
    rw [sub_neg_eq_add, ← div_eq_mul_inv] at h1
    have h1' : (∑' m : ℕ, (-1 : ℝ) ^ (m + 1) *
        Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * b))) =
        -Real.exp (-Real.pi * b) / (1 + Real.exp (-Real.pi * b)) := by
      rw [← h1]
      refine tsum_congr fun m ↦ ?_
      rw [← pow_succ' (-Real.exp (-Real.pi * b)) m,
        show -Real.exp (-Real.pi * b) = (-1 : ℝ) * Real.exp (-Real.pi * b) by ring,
        mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    set E : ℝ := Real.exp (Real.pi * b / 2)
    have hE : 0 < E := Real.exp_pos _
    have hEm2 : Real.exp (-Real.pi * b) = (E ^ 2)⁻¹ := by
      dsimp only [E]; rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
    have hEm1 : Real.exp (-(Real.pi * b / 2)) = E⁻¹ := Real.exp_neg _
    rw [h1', Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hEm2, hEm1]
    have hd1 : E + E⁻¹ ≠ 0 := by positivity
    have hd2 : 1 + (E ^ 2)⁻¹ ≠ 0 := by positivity
    field_simp [hE.ne', hd1, hd2]; ring
  have hT_geom : ∀ y : ℝ, |y| < a₀ / 2 →
      HasSum (fun j : ℕ ↦
        (if j = 0 then T a₀
         else (Real.pi / 2) * ((-Real.pi) ^ j / (j.factorial : ℝ)) *
           ∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * (((m + 1 : ℕ) : ℝ) ^ j) *
             Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * a₀))) * y ^ j)
        (T (a₀ + y)) := fun y hy ↦ by
    have hay_pos : 0 < a₀ + y := by linarith [(abs_lt.mp hy).1]
    let term : ℕ → ℕ → ℝ := fun m j ↦
      (Real.pi / 2) * (-1 : ℝ) ^ (m + 1) * Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * a₀)) *
        ((-(((m + 1 : ℕ) : ℝ) * Real.pi * y)) ^ j / (j.factorial : ℝ))
    have hdom : Summable fun p : ℕ × ℕ ↦ ‖term p.1 p.2‖ := by
      rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
      have hrow_exp : ∀ m : ℕ, HasSum (fun j : ℕ ↦ ‖term m j‖)
          ((Real.pi / 2) * Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * (a₀ - |y|)))) := fun m ↦ by
        have hexp : HasSum
            (fun j : ℕ ↦ (((m + 1 : ℕ) : ℝ) * Real.pi * |y|) ^ j / (j.factorial : ℝ))
            (Real.exp (((m + 1 : ℕ) : ℝ) * Real.pi * |y|)) := by
          simpa [Real.exp_eq_exp_ℝ, div_eq_inv_mul, smul_eq_mul, mul_comm] using
            NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (((m + 1 : ℕ) : ℝ) * Real.pi * |y|)
        have hmul := hexp.mul_left
          ((Real.pi / 2) * Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * a₀)))
        have hrhs : (Real.pi / 2) * Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * a₀)) *
            Real.exp (((m + 1 : ℕ) : ℝ) * Real.pi * |y|) =
            (Real.pi / 2) * Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * (a₀ - |y|))) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [hrhs] at hmul
        refine hmul.congr_fun fun j ↦ ?_
        dsimp only [term]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by positivity : 0 < Real.pi / 2),
          abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos (Real.exp_pos _),
          abs_div, abs_pow, abs_neg, abs_mul, abs_mul,
          abs_of_pos (by positivity : 0 < ((m + 1 : ℕ) : ℝ)),
          abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < (j.factorial : ℝ))]
      refine ⟨fun m ↦ (hrow_exp m).summable, ?_⟩
      simp_rw [fun m ↦ (hrow_exp m).tsum_eq]
      have hdiff_pos : a₀ / 2 ≤ a₀ - |y| := by linarith [(abs_lt.mp hy).2]
      have hq_lt : Real.exp (-(Real.pi * (a₀ / 2))) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
      refine (((summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt).mul_right
        (Real.exp (-(Real.pi * (a₀ / 2))))).mul_left (Real.pi / 2)).of_nonneg_of_le
        (fun _ ↦ by positivity) fun m ↦ ?_
      rw [← pow_succ, ← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hle : ((m + 1 : ℕ) : ℝ) * Real.pi * (a₀ / 2) ≤
          ((m + 1 : ℕ) : ℝ) * Real.pi * (a₀ - |y|) :=
        mul_le_mul_of_nonneg_left hdiff_pos (by positivity)
      linarith
    have hprod := Summable.of_norm hdom
    have hrow_sum : ∀ m : ℕ, (∑' j : ℕ, term m j) =
        (Real.pi / 2) * (-1 : ℝ) ^ (m + 1) *
          Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * (a₀ + y))) := fun m ↦ by
      have hexp : HasSum
          (fun j : ℕ ↦ (-(((m + 1 : ℕ) : ℝ) * Real.pi * y)) ^ j / (j.factorial : ℝ))
          (Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * y))) := by
        simpa [Real.exp_eq_exp_ℝ, div_eq_inv_mul, smul_eq_mul, mul_comm] using
          NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-(((m + 1 : ℕ) : ℝ) * Real.pi * y))
      have hmul : HasSum (fun j : ℕ ↦ term m j)
          (((Real.pi / 2) * (-1 : ℝ) ^ (m + 1) *
              Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * a₀))) *
            Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * y))) :=
        hexp.mul_left _
      rw [hmul.tsum_eq, mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hcol_hasSum :=
      (hasSum_ite_eq 0 (Real.pi / 4 : ℝ)).add (summable_tsum_snd_of_summable_norm hdom).hasSum
    have hrhs_tot : (Real.pi / 4) + (∑' j : ℕ, ∑' m : ℕ, term m j) = T (a₀ + y) := by
      rw [hprod.tsum_comm]
      simp_rw [hrow_sum]
      rw [htanh_pos (a₀ + y) hay_pos, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun m ↦ ?_
      ring
    rw [hrhs_tot] at hcol_hasSum
    refine hcol_hasSum.congr_fun fun j ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [↓reduceIte, pow_zero, mul_one]
      rw [htanh_pos a₀ ha₀, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun m ↦ ?_
      dsimp only [term]
      simp [mul_assoc]
    · simp only [hj0, ↓reduceIte, zero_add]
      have hterm_j : ∀ m : ℕ, term m j =
          ((Real.pi / 2) * ((-Real.pi) ^ j / (j.factorial : ℝ)) * y ^ j) *
            ((-1 : ℝ) ^ (m + 1) * (((m + 1 : ℕ) : ℝ) ^ j) *
              Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * a₀))) := fun m ↦ by
        dsimp only [term]
        have hp : (-(((m + 1 : ℕ) : ℝ) * Real.pi * y)) ^ j =
            (((m + 1 : ℕ) : ℝ) ^ j) * (-Real.pi) ^ j * y ^ j := by
          rw [show -(((m + 1 : ℕ) : ℝ) * Real.pi * y) =
            ((m + 1 : ℕ) : ℝ) * (-Real.pi) * y by ring, mul_pow, mul_pow]
        rw [hp]
        ring
      simp_rw [hterm_j, tsum_mul_left]
      ring
  have hd := iteratedDeriv_of_hasSum_pow (half_pos ha₀) hT_geom (2 * n - 1)
  have h2n1_ne : 2 * n - 1 ≠ 0 := by omega
  simp only [h2n1_ne, ↓reduceIte] at hd
  have hd_simp : iteratedDeriv (2 * n - 1) T a₀ =
      (Real.pi ^ (2 * n) / 2) * ∑' m : ℕ, (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) *
        Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * a₀)) := by
    rw [hd]
    have hodd_pi : (-Real.pi) ^ (2 * n - 1) = -(Real.pi ^ (2 * n - 1)) := by
      have hk : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
      rw [hk, pow_add (-Real.pi), pow_mul (-Real.pi), neg_sq, ← pow_mul, pow_one, mul_neg,
        pow_add Real.pi, pow_one]
    have hp : Real.pi * Real.pi ^ (2 * n - 1) = Real.pi ^ (2 * n) := by
      rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega]
    have hfac_ne : ((2 * n - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hneg_tsum : (∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) *
          Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * a₀))) =
        -(∑' m : ℕ, (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) *
          Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * a₀))) := by
      rw [← tsum_neg]
      exact tsum_congr fun m ↦ by rw [pow_succ (-1 : ℝ) m]; ring
    rw [hodd_pi, hneg_tsum]
    set S : ℝ := ∑' m : ℕ, (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) *
      Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * a₀))
    have hp2 : Real.pi / 2 * (-(Real.pi ^ (2 * n - 1)) / ((2 * n - 1).factorial : ℝ)) =
        -(Real.pi ^ (2 * n) / (2 * ((2 * n - 1).factorial : ℝ))) := by
      calc Real.pi / 2 * (-(Real.pi ^ (2 * n - 1)) / ((2 * n - 1).factorial : ℝ))
          = -((Real.pi * Real.pi ^ (2 * n - 1)) / (2 * ((2 * n - 1).factorial : ℝ))) := by ring
        _ = -(Real.pi ^ (2 * n) / (2 * ((2 * n - 1).factorial : ℝ))) := by rw [hp]
    rw [hp2]; field_simp [hfac_ne]
  have hrow := eisenstein_row_eq_iteratedDeriv_tanh hn a₀
  change _ = ((iteratedDeriv (2 * n - 1) T a₀ : ℝ) : ℂ) at hrow
  rw [hd_simp] at hrow
  have hpi_ne : (Real.pi : ℂ) ^ (2 * n) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  set S : ℝ := ∑' m : ℕ, (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) *
    Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * a₀))
  calc (((-1 : ℂ) ^ (n + 1) / (Real.pi : ℂ) ^ (2 * n)) * ((2 * n - 1).factorial : ℂ)) *
        (∑' n₁ : ℤ, (1 : ℂ) / ((2 * (n₁ : ℂ) - 1) + Complex.I * (a₀ : ℂ)) ^ (2 * n))
      = (2 / (Real.pi : ℂ) ^ (2 * n)) *
          (((((-1 : ℂ) ^ (n + 1) / 2) * ((2 * n - 1).factorial : ℂ)) *
            ∑' n₁ : ℤ, (1 : ℂ) / ((2 * (n₁ : ℂ) - 1) + Complex.I * (a₀ : ℂ)) ^ (2 * n))) := by
          field_simp [hpi_ne]
    _ = (2 / (Real.pi : ℂ) ^ (2 * n)) * (((Real.pi ^ (2 * n) / 2) * S : ℝ) : ℂ) := by
          rw [hrow]
    _ = (S : ℂ) := by
          push_cast; field_simp [hpi_ne]

/-! ### 2. Iterated Eisenstein Series for All $n \ge 1$ -/

/-- Iterated Eisenstein series representation of the even-order cumulants of
`discreteGaussianTheta3Measure c`, valid for all $c > 0$ and all $n \ge 1$ (including $n = 1$). -/
theorem cumulants_theta_3_Eisenstein_iterated {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    ((cumulant (Int.cast : ℤ → ℝ) (2 * n) (discreteGaussianTheta3Measure c) : ℝ) : ℂ) =
      (((-1 : ℂ) ^ (n + 1) / (Real.pi : ℂ) ^ (2 * n)) * ((2 * n - 1).factorial : ℂ)) *
        ∑' n₂ : ℤ, ∑' n₁ : ℤ,
          (1 : ℂ) / ((2 * (n₁ : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * (n₂ : ℂ) - 1)) ^ (2 * n) := by
  let pref : ℂ := ((-1 : ℂ) ^ (n + 1) / (Real.pi : ℂ) ^ (2 * n)) * ((2 * n - 1).factorial : ℂ)
  let row : ℤ → ℂ := fun n₂ ↦ pref * ∑' n₁ : ℤ,
    (1 : ℂ) / ((2 * (n₁ : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * (n₂ : ℂ) - 1)) ^ (2 * n)
  let R : ℕ → ℝ := fun l ↦ ∑' m : ℕ, (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) *
    Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * (c * (2 * (l : ℝ) + 1))))
  have hrow_pos : ∀ l : ℕ, row ((l + 1 : ℕ) : ℤ) = (R l : ℂ) := fun l ↦ by
    dsimp only [row, pref, R]
    have ha : 0 < c * (2 * (l : ℝ) + 1) := by positivity
    have hcast : ∀ n₁ : ℤ,
        (2 * (n₁ : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * (((l + 1 : ℕ) : ℤ) : ℂ) - 1) =
          (2 * (n₁ : ℂ) - 1) + Complex.I * ((c * (2 * (l : ℝ) + 1) : ℝ) : ℂ) := fun n₁ ↦ by
      push_cast; ring
    simp_rw [hcast]
    exact eisenstein_row_eval_pos hn ha
  have hrow_neg : ∀ l : ℕ, row (-(l : ℤ)) = (R l : ℂ) := fun l ↦ by
    rw [← hrow_pos l]
    dsimp only [row]
    congr 1
    refine (tsum_congr fun n₁ ↦ ?_).trans
      ((tsum_odd_shift_even_neg n (c * (2 * (l : ℝ) + 1))).trans (tsum_congr fun n₁ ↦ ?_))
    · congr 2; push_cast; ring
    · congr 2; push_cast; ring
  set q : ℝ := Real.exp (-Real.pi * c)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hexp_q : ∀ l m : ℕ,
      Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * (c * (2 * (l : ℝ) + 1)))) =
        (q ^ (2 * l + 1)) ^ (m + 1) := fun l m ↦ by
    dsimp only [q]
    rw [← pow_mul, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hdom : Summable (Function.uncurry fun l m : ℕ ↦
      ‖(-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) * (q ^ (2 * l + 1)) ^ (m + 1)‖) := by
    have hm_sum : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) * q ^ (m + 1) := by
      have h1 := (hasSum_pow_mul_geometric_of_norm_lt_one (2 * n - 1)
        (by rwa [Real.norm_eq_abs, abs_of_pos hq0] : ‖q‖ < 1)).summable
      rwa [← summable_nat_add_iff 1] at h1
    have hl_sum : Summable fun l : ℕ ↦ (q ^ 2) ^ l :=
      summable_geometric_of_lt_one (sq_nonneg q) (pow_lt_one₀ hq0.le hq1 two_ne_zero)
    refine (summable_mul_of_summable_norm (f := fun l : ℕ ↦ (q ^ 2) ^ l)
      (g := fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) * q ^ (m + 1))
      (by simpa [Real.norm_of_nonneg (pow_nonneg (sq_nonneg q) _)] using hl_sum)
      (hm_sum.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun ⟨l, m⟩ ↦ ?_
    dsimp only [Function.uncurry_apply_pair]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity), abs_of_pos (by positivity), ← pow_mul,
      show (2 * l + 1) * (m + 1) = 2 * (l * (m + 1)) + (m + 1) by ring, pow_add, pow_mul q 2]
    have hle : (q ^ 2) ^ (l * (m + 1)) ≤ (q ^ 2) ^ l :=
      pow_le_pow_of_le_one (sq_nonneg q) (pow_lt_one₀ hq0.le hq1 two_ne_zero).le
        (Nat.le_mul_of_pos_right l (Nat.succ_pos m))
    calc (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) * ((q ^ 2) ^ (l * (m + 1)) * q ^ (m + 1))
        = (q ^ 2) ^ (l * (m + 1)) * ((((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) * q ^ (m + 1)) := by ring
      _ ≤ (q ^ 2) ^ l * ((((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) * q ^ (m + 1)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
  have hprod := Summable.of_norm hdom
  have hR_eq : ∀ l : ℕ, R l = ∑' m : ℕ,
      (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) * (q ^ (2 * l + 1)) ^ (m + 1) :=
    fun l ↦ tsum_congr fun m ↦ by rw [hexp_q l m]
  have hR_sum : Summable R :=
    (summable_tsum_fst_of_summable_norm hdom).congr fun l ↦ (hR_eq l).symm
  have hR_c : Summable fun l : ℕ ↦ (R l : ℂ) := Complex.ofRealCLM.summable hR_sum
  have hs_nat : Summable fun k : ℕ ↦ row (k : ℤ) := by
    rw [← summable_nat_add_iff 1]
    exact hR_c.congr fun l ↦ (hrow_pos l).symm
  have hs_neg : Summable fun k : ℕ ↦ row (-(k + 1 : ℤ)) := by
    refine (hR_c.comp_injective Nat.succ_injective).congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    simpa [Nat.cast_add, Nat.cast_one] using (hrow_neg (k + 1)).symm
  have htsum_row : (∑' n₂ : ℤ, row n₂) = ((2 * ∑' l : ℕ, R l : ℝ) : ℂ) := by
    rw [tsum_of_nat_of_neg_add_one hs_nat hs_neg, hs_nat.tsum_eq_zero_add]
    have h0 : row (((0 : ℕ) : ℤ)) = (R 0 : ℂ) := by simpa using hrow_neg 0
    have hp1 : (∑' l : ℕ, row (((l + 1 : ℕ) : ℤ))) = ∑' l : ℕ, (R l : ℂ) :=
      tsum_congr hrow_pos
    have hn1 : (∑' k : ℕ, row (-(k + 1 : ℤ))) = ∑' k : ℕ, (R (k + 1) : ℂ) :=
      tsum_congr fun k ↦ by simpa [Nat.cast_add, Nat.cast_one] using hrow_neg (k + 1)
    have hrhs : ((2 * ∑' l : ℕ, R l : ℝ) : ℂ) = 2 * ∑' l : ℕ, (R l : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_tsum]
    have hsplit_R : (R 0 : ℂ) + (∑' k : ℕ, (R (k + 1) : ℂ)) = ∑' l : ℕ, (R l : ℂ) :=
      hR_c.tsum_eq_zero_add.symm
    rw [h0, hp1, hn1, hrhs, ← hsplit_R]
    ring
  have h2R : 2 * (∑' l : ℕ, R l) =
      cumulant (Int.cast : ℤ → ℝ) (2 * n) (discreteGaussianTheta3Measure c) := by
    simp_rw [hR_eq]
    rw [← hprod.tsum_comm, cumulants_theta_3 hc hn, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hcol : (∑' l : ℕ, (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) *
          (q ^ (2 * l + 1)) ^ (m + 1)) =
        ((-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) * q ^ (m + 1)) *
          ∑' l : ℕ, ((q ^ 2) ^ (m + 1)) ^ l := by
      rw [← tsum_mul_left]
      refine tsum_congr fun l ↦ ?_
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      calc (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) * q ^ ((2 * l + 1) * (m + 1))
          = (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) *
              (q ^ (m + 1) * q ^ (2 * (m + 1) * l)) := by rw [← pow_add]; congr 2; ring
        _ = ((-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) * q ^ (m + 1)) *
              q ^ (2 * ((m + 1) * l)) := by rw [Nat.mul_assoc 2 (m + 1) l]; ring
    rw [hcol, tsum_geometric_of_lt_one (by positivity)
      (pow_lt_one₀ (sq_nonneg q) (pow_lt_one₀ hq0.le hq1 two_ne_zero) (by omega : m + 1 ≠ 0)),
      ← div_eq_mul_inv]
    have hsh := q_div_one_sub_q_sq_eq_inv_two_sinh hc m
    dsimp only [q]
    calc 2 * ((-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) * Real.exp (-Real.pi * c) ^ (m + 1) /
            (1 - (Real.exp (-Real.pi * c) ^ 2) ^ (m + 1)))
        = 2 * (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) *
            (Real.exp (-Real.pi * c) ^ (m + 1) /
              (1 - (Real.exp (-Real.pi * c) ^ 2) ^ (m + 1))) := by ring
      _ = 2 * (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) *
            (1 / (2 * Real.sinh (c * ((m + 1 : ℕ) : ℝ) * Real.pi))) := by rw [hsh]
      _ = (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) /
            Real.sinh (c * ((m + 1 : ℕ) : ℝ) * Real.pi) := by ring
  have hfact : pref * (∑' n₂ : ℤ, ∑' n₁ : ℤ,
      (1 : ℂ) / ((2 * (n₁ : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * (n₂ : ℂ) - 1)) ^ (2 * n)) =
      ∑' n₂ : ℤ, row n₂ := by
    dsimp only [row]
    rw [tsum_mul_left]
  change _ = pref * _
  rw [hfact, htsum_row, h2R]

/-- Iterated Eisenstein series representation of the even-order cumulants of
`discreteGaussianTheta2Measure c`, valid for all $c > 0$ and all $n \ge 1$ (including $n = 1$). -/
theorem cumulants_theta_2_Eisenstein_iterated {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    ((cumulant (Int.cast : ℤ → ℝ) (2 * n) (discreteGaussianTheta2Measure c) : ℝ) : ℂ) =
      (((-1 : ℂ) ^ (n + 1) / (Real.pi : ℂ) ^ (2 * n)) * ((2 * n - 1).factorial : ℂ)) *
        ∑' n₂ : ℤ, ∑' n₁ : ℤ,
          (1 : ℂ) / ((2 * (n₁ : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * (n₂ : ℂ))) ^ (2 * n) := by
  let pref : ℂ := ((-1 : ℂ) ^ (n + 1) / (Real.pi : ℂ) ^ (2 * n)) * ((2 * n - 1).factorial : ℂ)
  let row : ℤ → ℂ := fun n₂ ↦ pref * ∑' n₁ : ℤ,
    (1 : ℂ) / ((2 * (n₁ : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * (n₂ : ℂ))) ^ (2 * n)
  let S : ℕ → ℝ := fun l ↦ ∑' m : ℕ, (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) *
    Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * (2 * c * ((l + 1 : ℕ) : ℝ))))
  have hrow_zero : row 0 = ((-(1 / 2) * eulerFun (2 * n - 1) 0 : ℝ) : ℂ) := by
    dsimp only [row, pref]
    simpa using eisenstein_row_eval_zero hn
  have hrow_pos : ∀ l : ℕ, row ((l + 1 : ℕ) : ℤ) = (S l : ℂ) := fun l ↦ by
    dsimp only [row, pref, S]
    have ha : 0 < 2 * c * ((l + 1 : ℕ) : ℝ) := by positivity
    have hcast : ∀ n₁ : ℤ,
        (2 * (n₁ : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * (((l + 1 : ℕ) : ℤ) : ℂ)) =
          (2 * (n₁ : ℂ) - 1) + Complex.I * ((2 * c * ((l + 1 : ℕ) : ℝ) : ℝ) : ℂ) := fun n₁ ↦ by
      push_cast; ring
    simp_rw [hcast]
    exact eisenstein_row_eval_pos hn ha
  have hrow_neg : ∀ l : ℕ, row (-(l + 1 : ℤ)) = (S l : ℂ) := fun l ↦ by
    rw [← hrow_pos l]
    dsimp only [row]
    congr 1
    refine (tsum_congr fun n₁ ↦ ?_).trans
      ((tsum_odd_shift_even_neg n (2 * c * ((l + 1 : ℕ) : ℝ))).trans (tsum_congr fun n₁ ↦ ?_))
    · congr 2; push_cast; ring
    · congr 2; push_cast; ring
  set q2 : ℝ := Real.exp (-Real.pi * c) ^ 2
  have hq2_pos : 0 < q2 := by positivity
  have hq2_lt : q2 < 1 := pow_lt_one₀ (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])) two_ne_zero
  have hexp_q2 : ∀ l m : ℕ,
      Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.pi * (2 * c * ((l + 1 : ℕ) : ℝ)))) =
        (q2 ^ (l + 1)) ^ (m + 1) := fun l m ↦ by
    dsimp only [q2]
    rw [← pow_mul, ← pow_mul, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hdom : Summable (Function.uncurry fun l m : ℕ ↦
      ‖(-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) * (q2 ^ (l + 1)) ^ (m + 1)‖) := by
    have hm_sum : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) * q2 ^ (m + 1) := by
      have h1 := (hasSum_pow_mul_geometric_of_norm_lt_one (2 * n - 1)
        (by rwa [Real.norm_eq_abs, abs_of_pos hq2_pos] : ‖q2‖ < 1)).summable
      rwa [← summable_nat_add_iff 1] at h1
    have hl_sum : Summable fun l : ℕ ↦ q2 ^ l :=
      summable_geometric_of_lt_one hq2_pos.le hq2_lt
    refine (summable_mul_of_summable_norm (f := fun l : ℕ ↦ q2 ^ l)
      (g := fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) * q2 ^ (m + 1))
      (by simpa [Real.norm_of_nonneg (pow_nonneg hq2_pos.le _)] using hl_sum)
      (hm_sum.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun ⟨l, m⟩ ↦ ?_
    dsimp only [Function.uncurry_apply_pair]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity), abs_of_pos (by positivity), ← pow_mul,
      show (l + 1) * (m + 1) = l * (m + 1) + (m + 1) by ring, pow_add]
    have hle : q2 ^ (l * (m + 1)) ≤ q2 ^ l :=
      pow_le_pow_of_le_one hq2_pos.le hq2_lt.le (Nat.le_mul_of_pos_right l (Nat.succ_pos m))
    calc (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) * (q2 ^ (l * (m + 1)) * q2 ^ (m + 1))
        = q2 ^ (l * (m + 1)) * ((((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) * q2 ^ (m + 1)) := by ring
      _ ≤ q2 ^ l * ((((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) * q2 ^ (m + 1)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
  have hprod := Summable.of_norm hdom
  have hS_eq : ∀ l : ℕ, S l = ∑' m : ℕ,
      (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) * (q2 ^ (l + 1)) ^ (m + 1) :=
    fun l ↦ tsum_congr fun m ↦ by rw [hexp_q2 l m]
  have hS_sum : Summable S :=
    (summable_tsum_fst_of_summable_norm hdom).congr fun l ↦ (hS_eq l).symm
  have hS_c : Summable fun l : ℕ ↦ (S l : ℂ) := Complex.ofRealCLM.summable hS_sum
  have hs_nat : Summable fun k : ℕ ↦ row (k : ℤ) := by
    rw [← summable_nat_add_iff 1]
    exact hS_c.congr fun l ↦ (hrow_pos l).symm
  have hs_neg : Summable fun k : ℕ ↦ row (-(k + 1 : ℤ)) :=
    hS_c.congr fun l ↦ (hrow_neg l).symm
  have htsum_row : (∑' n₂ : ℤ, row n₂) =
      ((-(1 / 2) * eulerFun (2 * n - 1) 0 + 2 * ∑' l : ℕ, S l : ℝ) : ℂ) := by
    rw [tsum_of_nat_of_neg_add_one hs_nat hs_neg, hs_nat.tsum_eq_zero_add, Nat.cast_zero,
      hrow_zero, tsum_congr hrow_pos, tsum_congr hrow_neg]
    have hrhs : ((-(1 / 2) * eulerFun (2 * n - 1) 0 + 2 * ∑' l : ℕ, S l : ℝ) : ℂ) =
        ((-(1 / 2) * eulerFun (2 * n - 1) 0 : ℝ) : ℂ) + 2 * ∑' l : ℕ, (S l : ℂ) := by
      rw [Complex.ofReal_add, Complex.ofReal_mul 2, Complex.ofReal_ofNat, Complex.ofReal_tsum]
    rw [hrhs]
    ring
  have h2S : -(1 / 2) * eulerFun (2 * n - 1) 0 + 2 * (∑' l : ℕ, S l) =
      cumulant (Int.cast : ℤ → ℝ) (2 * n) (discreteGaussianTheta2Measure c) := by
    simp_rw [hS_eq]
    rw [← hprod.tsum_comm, cumulants_theta_2 hc hn, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun m ↦ ?_
    have hcol : (∑' l : ℕ, (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) *
          (q2 ^ (l + 1)) ^ (m + 1)) =
        ((-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) * q2 ^ (m + 1)) *
          ∑' l : ℕ, (q2 ^ (m + 1)) ^ l := by
      rw [← tsum_mul_left]
      refine tsum_congr fun l ↦ ?_
      rw [← pow_mul, ← pow_mul, show (l + 1) * (m + 1) = (m + 1) + (m + 1) * l by ring, pow_add]
      ring
    rw [hcol, tsum_geometric_of_lt_one (by positivity)
      (pow_lt_one₀ hq2_pos.le hq2_lt (by omega : m + 1 ≠ 0)), ← div_eq_mul_inv]
    have hsh := q_sq_div_one_sub_q_sq_eq_exp_div_two_sinh hc m
    dsimp only [q2]
    calc 2 * ((-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) *
            (Real.exp (-Real.pi * c) ^ 2) ^ (m + 1) /
            (1 - (Real.exp (-Real.pi * c) ^ 2) ^ (m + 1)))
        = 2 * (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) *
            ((Real.exp (-Real.pi * c) ^ 2) ^ (m + 1) /
              (1 - (Real.exp (-Real.pi * c) ^ 2) ^ (m + 1))) := by ring
      _ = 2 * (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) *
            (Real.exp (-c * ((m + 1 : ℕ) : ℝ) * Real.pi) /
              (2 * Real.sinh (c * ((m + 1 : ℕ) : ℝ) * Real.pi))) := by rw [hsh]
      _ = (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) *
            (Real.exp (-c * ((m + 1 : ℕ) : ℝ) * Real.pi) /
              Real.sinh (c * ((m + 1 : ℕ) : ℝ) * Real.pi)) := by ring
  have hfact : pref * (∑' n₂ : ℤ, ∑' n₁ : ℤ,
      (1 : ℂ) / ((2 * (n₁ : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * (n₂ : ℂ))) ^ (2 * n)) =
      ∑' n₂ : ℤ, row n₂ := by
    dsimp only [row]
    rw [tsum_mul_left]
  change _ = pref * _
  rw [hfact, htsum_row, h2S]

/-! ### 3. Unconditional $\mathbb{Z} \times \mathbb{Z}$ Summability for $n \ge 2$ -/

private lemma summable_eisenstein_lattice {n : ℕ} (hn : 2 ≤ n) {b : ℤ → ℝ}
    (hb : Summable fun n₂ : ℤ ↦ 1 / (1 + (b n₂) ^ 2)) :
    Summable fun p : ℤ × ℤ ↦
      ‖(1 : ℂ) / ((2 * (p.1 : ℂ) - 1) + Complex.I * (b p.2 : ℂ)) ^ (2 * n)‖ := by
  have hu : Summable fun n₁ : ℤ ↦ 1 / (2 * (n₁ : ℝ) - 1) ^ 2 := by
    refine (summable_odd_shift_inv_pow le_rfl 0).congr fun n₁ ↦ ?_
    have hsub : (2 * (n₁ : ℂ) - 1) + Complex.I * ((0 : ℝ) : ℂ) =
        ((2 * (n₁ : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine (summable_mul_of_summable_norm
    (f := fun n₁ : ℤ ↦ 1 / (2 * (n₁ : ℝ) - 1) ^ 2)
    (g := fun n₂ : ℤ ↦ 1 / (1 + (b n₂) ^ 2))
    (hu.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm)
    (hb.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun ⟨n₁, n₂⟩ ↦ ?_
  dsimp only [Function.uncurry_apply_pair]
  set z : ℂ := (2 * (n₁ : ℂ) - 1) + Complex.I * (b n₂ : ℂ)
  have hz_sq : ‖z‖ ^ 2 = (2 * (n₁ : ℝ) - 1) ^ 2 + (b n₂) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hre : z.re = 2 * (n₁ : ℝ) - 1 := by simp [z]
    have him : z.im = b n₂ := by simp [z]
    rw [Complex.normSq_apply, hre, him, sq, sq]
  have hu_ge1 : 1 ≤ |2 * (n₁ : ℝ) - 1| := by
    have hne : (2 * n₁ - 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast Int.one_le_abs hne
  have hu_sq_ge1 : 1 ≤ (2 * (n₁ : ℝ) - 1) ^ 2 := by nlinarith [sq_abs (2 * (n₁ : ℝ) - 1)]
  have hz_ge1 : 1 ≤ ‖z‖ := by
    have h : 1 ≤ ‖z‖ ^ 2 := by linarith [sq_nonneg (b n₂)]
    nlinarith [norm_nonneg z]
  have hz_pow_ge : (2 * (n₁ : ℝ) - 1) ^ 2 * (1 + (b n₂) ^ 2) ≤ ‖z‖ ^ (2 * n) := by
    have h4 : (2 * (n₁ : ℝ) - 1) ^ 2 * (1 + (b n₂) ^ 2) ≤ ‖z‖ ^ 4 := by
      have hsq2 : ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
      rw [hsq2, hz_sq]
      nlinarith [sq_nonneg (b n₂)]
    exact h4.trans (pow_le_pow_right₀ hz_ge1 (by omega : 4 ≤ 2 * n))
  rw [norm_div, norm_one, norm_pow, one_div_mul_one_div]
  exact one_div_le_one_div_of_le (by positivity) hz_pow_ge

private lemma summable_inv_one_add_even_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n₂ : ℤ ↦ 1 / (1 + (c * (2 * (n₂ : ℝ))) ^ 2) := by
  have hp : Summable fun k : ℕ ↦ (1 / (4 * c ^ 2)) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    rw [← summable_nat_add_iff 1] at h
    exact (h.congr fun _ ↦ (one_div _).symm).mul_left _
  let g : ℤ → ℝ := fun n₂ ↦ 1 / (1 + (c * (2 * (n₂ : ℝ))) ^ 2)
  have hnat : Summable fun k : ℕ ↦ g (k : ℤ) := by
    rw [← summable_nat_add_iff 1]
    refine hp.of_nonneg_of_le
      (fun _ ↦ by dsimp only [g, Function.comp_apply]; positivity) fun k ↦ ?_
    dsimp only [g, Function.comp_apply]
    rw [one_div_mul_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    push_cast
    nlinarith
  have hneg : Summable fun k : ℕ ↦ g (-((k : ℤ) + 1)) := by
    refine hp.of_nonneg_of_le (fun _ ↦ by dsimp only [g]; positivity) fun k ↦ ?_
    dsimp only [g]
    rw [one_div_mul_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    push_cast
    nlinarith
  exact Summable.of_nat_of_neg_add_one hnat hneg

private lemma summable_inv_one_add_odd_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n₂ : ℤ ↦ 1 / (1 + (c * (2 * (n₂ : ℝ) - 1)) ^ 2) := by
  have hp : Summable fun k : ℕ ↦ (1 / c ^ 2) * (1 / (2 * (k : ℝ) + 1) ^ 2) := by
    have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    rw [← summable_nat_add_iff 1] at h
    refine ((h.congr fun _ ↦ (one_div _).symm).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ ?_).mul_left _
    exact one_div_le_one_div_of_le (by positivity)
      (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k])
  let g : ℤ → ℝ := fun n₂ ↦ 1 / (1 + (c * (2 * (n₂ : ℝ) - 1)) ^ 2)
  have hnat : Summable fun k : ℕ ↦ g (k : ℤ) := by
    rw [← summable_nat_add_iff 1]
    refine hp.of_nonneg_of_le
      (fun _ ↦ by dsimp only [g, Function.comp_apply]; positivity) fun k ↦ ?_
    dsimp only [g, Function.comp_apply]
    rw [one_div_mul_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    push_cast
    nlinarith
  have hneg : Summable fun k : ℕ ↦ g (-((k : ℤ) + 1)) := by
    refine (hp.comp_injective Nat.succ_injective).of_nonneg_of_le
      (fun _ ↦ by dsimp only [g]; positivity) fun k ↦ ?_
    dsimp only [g, Function.comp_apply]
    rw [one_div_mul_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    push_cast
    nlinarith
  exact Summable.of_nat_of_neg_add_one hnat hneg

/-- Unconditional summability on $\mathbb{Z} \times \mathbb{Z}$ of the Eisenstein lattice series
for `discreteGaussianTheta2Measure c` for all $c > 0$ and $n \ge 2$. -/
theorem summable_theta2_eisenstein {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    Summable fun p : ℤ × ℤ ↦
      (1 : ℂ) / ((2 * (p.1 : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * (p.2 : ℂ))) ^ (2 * n) := by
  refine Summable.of_norm ((summable_eisenstein_lattice hn
    (summable_inv_one_add_even_sq hc)).congr fun ⟨n₁, n₂⟩ ↦ ?_)
  congr 3; push_cast; ring

/-- Unconditional summability on $\mathbb{Z} \times \mathbb{Z}$ of the Eisenstein lattice series
for `discreteGaussianTheta3Measure c` for all $c > 0$ and $n \ge 2$. -/
theorem summable_theta3_eisenstein {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    Summable fun p : ℤ × ℤ ↦
      (1 : ℂ) / ((2 * (p.1 : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * (p.2 : ℂ) - 1)) ^ (2 * n) := by
  refine Summable.of_norm ((summable_eisenstein_lattice hn
    (summable_inv_one_add_odd_sq hc)).congr fun ⟨n₁, n₂⟩ ↦ ?_)
  congr 3; push_cast; ring

/-- Unconditional $\mathbb{Z} \times \mathbb{Z}$ Eisenstein series representation of
$\kappa_{2n}(\theta_2(c))$ for all $c > 0$ and $n \ge 2$. -/
theorem cumulants_theta_2_Eisenstein {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    ((cumulant (Int.cast : ℤ → ℝ) (2 * n) (discreteGaussianTheta2Measure c) : ℝ) : ℂ) =
      (((-1 : ℂ) ^ (n + 1) / (Real.pi : ℂ) ^ (2 * n)) * ((2 * n - 1).factorial : ℂ)) *
        ∑' p : ℤ × ℤ,
          (1 : ℂ) / ((2 * (p.1 : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * (p.2 : ℂ))) ^ (2 * n) := by
  have hs := summable_theta2_eisenstein hc hn
  rw [cumulants_theta_2_Eisenstein_iterated hc (by omega : 1 ≤ n), hs.tsum_comm,
    ← hs.tsum_prod' (fun b ↦ hs.comp_injective (Prod.mk_right_injective b))]

/-- Unconditional $\mathbb{Z} \times \mathbb{Z}$ Eisenstein series representation of
$\kappa_{2n}(\theta_3(c))$ for all $c > 0$ and $n \ge 2$. -/
theorem cumulants_theta_3_Eisenstein {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    ((cumulant (Int.cast : ℤ → ℝ) (2 * n) (discreteGaussianTheta3Measure c) : ℝ) : ℂ) =
      (((-1 : ℂ) ^ (n + 1) / (Real.pi : ℂ) ^ (2 * n)) * ((2 * n - 1).factorial : ℂ)) *
        ∑' p : ℤ × ℤ,
          (1 : ℂ) /
            ((2 * (p.1 : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * (p.2 : ℂ) - 1)) ^ (2 * n) := by
  have hs := summable_theta3_eisenstein hc hn
  rw [cumulants_theta_3_Eisenstein_iterated hc (by omega : 1 ≤ n), hs.tsum_comm,
    ← hs.tsum_prod' (fun b ↦ hs.comp_injective (Prod.mk_right_injective b))]

/-! ### 4. Weight-2 ($n = 1$) Non-Summability Counterexamples on $\mathbb{Z} \times \mathbb{Z}$ -/

private lemma not_summable_weight_two_lattice {b : ℤ → ℝ} {M : ℝ} (hM : 1 ≤ M)
    (hb : ∀ m : ℕ, |b ((m + 1 : ℕ) : ℤ)| ≤ 2 * M * ((m + 1 : ℕ) : ℝ)) :
    ¬ Summable fun p : ℤ × ℤ ↦
      (1 : ℂ) / ((2 * (p.1 : ℂ) - 1) + Complex.I * (b p.2 : ℂ)) ^ 2 := by
  intro hsum
  have hnorm : Summable fun p : ℤ × ℤ ↦
      ‖(1 : ℂ) / ((2 * (p.1 : ℂ) - 1) + Complex.I * (b p.2 : ℂ)) ^ 2‖ := hsum.norm
  let emb : ℕ × ℕ → ℤ × ℤ := fun q ↦ (((q.1 + 1 : ℕ) : ℤ), ((q.2 + 1 : ℕ) : ℤ))
  have hemb_inj : Function.Injective emb := by
    intro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ h
    simp only [emb, Prod.mk.injEq, Nat.cast_inj, Nat.add_right_cancel_iff] at h
    exact Prod.ext h.1 h.2
  have hnat_prod := hnorm.comp_injective hemb_inj
  let g : ℕ × ℕ → ℝ := fun q ↦
    ‖(1 : ℂ) / ((2 * (((q.1 + 1 : ℕ) : ℤ) : ℂ) - 1) +
      Complex.I * (b ((q.2 + 1 : ℕ) : ℤ) : ℂ)) ^ 2‖
  change Summable g at hnat_prod
  obtain ⟨hrow, houter⟩ := (summable_prod_of_nonneg (f := g) (fun _ ↦ norm_nonneg _)).mp hnat_prod
  have hharm : Summable fun k : ℕ ↦ (1 / (8 * M ^ 2)) * (1 / ((k + 1 : ℕ) : ℝ)) := by
    refine houter.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hfin : (∑ m ∈ Finset.range (k + 1), g (k, m)) ≤ ∑' m : ℕ, g (k, m) :=
      (hrow k).sum_le_tsum (Finset.range (k + 1)) fun _ _ ↦ norm_nonneg _
    refine le_trans ?_ hfin
    have hterm_ge : ∀ m ∈ Finset.range (k + 1),
        (1 / (8 * M ^ 2)) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤ g (k, m) := fun m hm ↦ by
      have hmk : ((m + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
      dsimp only [g]
      set z : ℂ := (2 * (((k + 1 : ℕ) : ℤ) : ℂ) - 1) + Complex.I * (b ((m + 1 : ℕ) : ℤ) : ℂ)
      have hz_sq : ‖z‖ ^ 2 = (2 * (k : ℝ) + 1) ^ 2 + (b ((m + 1 : ℕ) : ℤ)) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        have hre : z.re = 2 * (k : ℝ) + 1 := by simp [z]; ring
        have him : z.im = b ((m + 1 : ℕ) : ℤ) := by simp [z]
        rw [Complex.normSq_apply, hre, him, sq, sq]
      have hu_le : 2 * (k : ℝ) + 1 ≤ 2 * M * ((k + 1 : ℕ) : ℝ) := by
        push_cast
        nlinarith
      have hv_le : |b ((m + 1 : ℕ) : ℤ)| ≤ 2 * M * ((k + 1 : ℕ) : ℝ) :=
        (hb m).trans (mul_le_mul_of_nonneg_left hmk (by positivity))
      have hz_le : ‖z‖ ^ 2 ≤ 8 * M ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        rw [hz_sq, ← sq_abs (b ((m + 1 : ℕ) : ℤ))]
        have h1 := pow_le_pow_left₀ (by positivity) hu_le 2
        have h2 := pow_le_pow_left₀ (abs_nonneg _) hv_le 2
        nlinarith
      have hz_pos : 0 < ‖z‖ ^ 2 := by rw [hz_sq]; positivity
      rw [norm_div, norm_one, norm_pow, one_div_mul_one_div]
      exact one_div_le_one_div_of_le hz_pos hz_le
    calc (1 / (8 * M ^ 2)) * (1 / ((k + 1 : ℕ) : ℝ))
        = ((k + 1 : ℕ) : ℝ) * ((1 / (8 * M ^ 2)) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
            have hkne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hkne]
      _ = ∑ _m ∈ Finset.range (k + 1),
            (1 / (8 * M ^ 2)) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.range (k + 1), g (k, m) := Finset.sum_le_sum hterm_ge
  have hinv : Summable fun k : ℕ ↦ (k : ℝ)⁻¹ := by
    rw [← summable_nat_add_iff 1]
    have hmul := hharm.mul_left (8 * M ^ 2)
    refine hmul.congr fun k ↦ ?_
    have hM_ne : 8 * M ^ 2 ≠ 0 := by positivity
    field_simp [hM_ne]
  exact Real.not_summable_natCast_inv hinv

/-- Sharpness counterexample at $n = 1$ (weight $2$): the Eisenstein lattice family for
`discreteGaussianTheta2Measure c` is not unconditionally summable on $\mathbb{Z} \times \mathbb{Z}$
for any $c > 0$. -/
theorem not_summable_theta2_eisenstein_one {c : ℝ} (hc : 0 < c) :
    ¬ Summable fun p : ℤ × ℤ ↦
      (1 : ℂ) / ((2 * (p.1 : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * (p.2 : ℂ))) ^ 2 := by
  intro hs
  refine not_summable_weight_two_lattice (b := fun n₂ : ℤ ↦ c * (2 * (n₂ : ℝ)))
    (M := max 1 c) (le_max_left 1 c)
    (fun m ↦ by
      have hcM : c ≤ max 1 c := le_max_right 1 c
      rw [Int.cast_natCast, abs_of_pos (by positivity)]
      nlinarith) ?_
  refine hs.congr fun ⟨n₁, n₂⟩ ↦ ?_
  congr 2; push_cast; ring

/-- Sharpness counterexample at $n = 1$ (weight $2$): the Eisenstein lattice family for
`discreteGaussianTheta3Measure c` is not unconditionally summable on $\mathbb{Z} \times \mathbb{Z}$
for any $c > 0$. -/
theorem not_summable_theta3_eisenstein_one {c : ℝ} (hc : 0 < c) :
    ¬ Summable fun p : ℤ × ℤ ↦
      (1 : ℂ) / ((2 * (p.1 : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * (p.2 : ℂ) - 1)) ^ 2 := by
  intro hs
  refine not_summable_weight_two_lattice (b := fun n₂ : ℤ ↦ c * (2 * (n₂ : ℝ) - 1))
    (M := max 1 c) (le_max_left 1 c)
    (fun m ↦ by
      have hcM : c ≤ max 1 c := le_max_right 1 c
      have hpos : 0 < 2 * (((m + 1 : ℕ) : ℤ) : ℝ) - 1 := by push_cast; linarith
      rw [abs_of_pos (mul_pos hc hpos)]
      push_cast
      nlinarith) ?_
  refine hs.congr fun ⟨n₁, n₂⟩ ↦ ?_
  congr 2; push_cast; ring

end Papers.arxiv_2303_05942

end

end
