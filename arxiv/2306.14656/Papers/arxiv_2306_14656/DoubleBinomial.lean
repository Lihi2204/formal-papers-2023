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
public import Papers.arxiv_2306_14656.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Papers.arxiv_2306_14656.IntegralRepr
import TauCeti.Analysis.Complex.Sqrt

/-!
# Double-Binomial Series, Slit-Plane Geometry, and Power-Series Continuation

Analytic and combinatorial foundations for the generating functions and discrete Laplace transforms
in Section 4.3 and Theorem 1.3 of *Discrete Bessel functions and discrete wave equation*
(`arXiv:2306.14656` by Amar Bašić, Lejla Smajlović, and Zenan Šabanac):

1. **Finite and hypergeometric series expansions** (`discreteI_nat_eq_sum`,
   `backDiscreteI_nat_succ_hasSum`, `hasSum_centralBinom_mul`, `hasSum_double_binomial`).
2. **Principal-branch square-root identities** (`complex_sqrt_eq_of_sq_eq`, `sqrt_div_eq_of_re_pos`,
   `sqrt_div_eq_neg_of_re_neg`, `re_mul_sqrt_sub_sq_pos`, `sqrt_add_sq_div_re_pos`).
3. **Cauchy power-series continuation and slit-plane geometry** (`hasSum_of_analyticOnNhd_ball`,
   `fwdDisk_slitPlane`, `backDisk_slitPlane`, `norm_backDiscreteJ_le_of_abs_im_lt_one`) extending
   convergent power series to their exact maximal disks of holomorphy.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_14656

open Complex Filter Finset Polynomial Topology
open scoped Nat NNReal ENNReal

section DoubleBinomialAndBranch

/-- Uniqueness of the principal complex square root from its square and right-half-plane sign. -/
theorem complex_sqrt_eq_of_sq_eq {x y : ℂ} (hsq : y ^ 2 = x)
    (hy : 0 < y.re ∨ y.re = 0 ∧ 0 ≤ y.im) :
    Complex.sqrt x = y := by
  have hdiff : (Complex.sqrt x - y) * (Complex.sqrt x + y) = 0 := by
    calc
      (Complex.sqrt x - y) * (Complex.sqrt x + y) = (Complex.sqrt x) ^ 2 - y ^ 2 := by ring
      _ = 0 := by rw [Complex.sq_sqrt, hsq, sub_self]
  rcases mul_eq_zero.mp hdiff with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · have hneg : Complex.sqrt x = -y := eq_neg_of_add_eq_zero_left hadd
    have hs_re : 0 ≤ (Complex.sqrt x).re := Complex.sqrt_re_nonneg x
    rw [hneg, neg_re] at hs_re
    rcases hy with hy_pos | ⟨hy_re0, hy_im_nonneg⟩
    · linarith
    · have hy_im0 : y.im = 0 := by
        have hx_im : x.im = 0 := by rw [← hsq]; simp [sq, mul_im, hy_re0]
        have hs_im : 0 ≤ (Complex.sqrt x).im := Complex.sqrt_im_nonneg (by linarith)
        rw [hneg, neg_im] at hs_im
        linarith
      have hy0 : y = 0 := Complex.ext hy_re0 hy_im0
      rw [hneg, hy0, neg_zero]

lemma ascPochhammer_eval_duplication (m : ℂ) (k : ℕ) :
    (4 : ℂ) ^ k * (ascPochhammer ℂ k).eval (m / 2) *
        (ascPochhammer ℂ k).eval (m / 2 + 1 / 2) =
      (ascPochhammer ℂ (2 * k)).eval m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    conv_rhs => rw [h2, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    rw [← ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]
    push_cast
    ring

lemma factorial_mul_ascPochhammer_nat (n k : ℕ) :
    (n ! : ℂ) * (ascPochhammer ℂ k).eval ((n : ℂ) + 1) = ((n + k)! : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : n + (k + 1) = (n + k) + 1 := by omega
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, h1, Nat.factorial_succ]
    push_cast
    ring

private lemma factorial_mul_ascPochhammer_real (n k : ℕ) :
    (n ! : ℝ) * (ascPochhammer ℝ k).eval ((n : ℝ) + 1) = ((n + k)! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : n + (k + 1) = (n + k) + 1 := by omega
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, h1, Nat.factorial_succ]
    push_cast
    ring

lemma ascPochhammer_eval_neg_nat_of_lt {n t : ℕ} (htn : t < n) :
    (ascPochhammer ℂ n).eval (-(t : ℂ)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt htn
  induction m with
  | zero =>
    rw [ascPochhammer_succ_eval]
    simp
  | succ m ih =>
    have h1 : t + (m + 1) + 1 = (t + m + 1) + 1 := by ring
    rw [h1, ascPochhammer_succ_eval, ih (by omega), zero_mul]

private lemma neg_half_pow_mul_ascPochhammer_neg_nat {n t : ℕ} (hnt : n ≤ t) (c : ℂ) :
    (-c / 2) ^ n * (ascPochhammer ℂ n).eval (-(t : ℂ)) =
      (c / 2) ^ n * ((t ! : ℂ) / ((t - n)! : ℂ)) := by
  induction n with
  | zero =>
    have ht_ne : (t ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr t.factorial_ne_zero
    simp [div_self ht_ne]
  | succ n ih =>
    have hnt' : n ≤ t := by omega
    have hsub : t - n = (t - (n + 1)) + 1 := by omega
    have hsub_ne : ((t - (n + 1))! : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (t - (n + 1)).factorial_ne_zero
    have hsub_nat : t = n + (t - (n + 1)) + 1 := by omega
    rw [ascPochhammer_succ_eval, pow_succ, ← mul_assoc, mul_right_comm _ (-c / 2), ih hnt',
      hsub, Nat.factorial_succ, pow_succ]
    generalize hm : t - (n + 1) = m at hsub_ne hsub_nat ⊢
    have htn_cast : (t : ℂ) = (n : ℂ) + (m : ℂ) + 1 := by exact_mod_cast hsub_nat
    push_cast
    rw [htn_cast]
    field_simp [hsub_ne]
    ring

private lemma ascPochhammer_eval_neg_nat_even {d k : ℕ} (hk : 2 * k ≤ d) :
    (ascPochhammer ℂ (2 * k)).eval (-(d : ℂ)) = ((d ! : ℂ) / ((d - 2 * k)! : ℂ)) := by
  have h1 := neg_half_pow_mul_ascPochhammer_neg_nat (n := 2 * k) (t := d) hk (-2 : ℂ)
  have hbase : (-(-2 : ℂ) / 2) = 1 := by ring
  have hbase2 : ((-2 : ℂ) / 2) ^ (2 * k) = 1 := by
    rw [show (-2 : ℂ) / 2 = -1 by ring, pow_mul, neg_one_sq, one_pow]
  rw [hbase, one_pow, one_mul, hbase2, one_mul] at h1
  exact h1

lemma discreteI_nat_eq_sum (n t : ℕ) (c : ℂ) :
    discreteI n c t =
      if n ≤ t then
        ∑ k ∈ Finset.range ((t - n) / 2 + 1),
          ((t ! : ℂ) / ((k ! : ℂ) * ((n + k)! : ℂ) * ((t - n - 2 * k)! : ℂ))) *
            (c / 2) ^ (n + 2 * k)
      else 0 := by
  rw [discreteI_of_nonneg n c (Int.natCast_nonneg t)]
  simp only [Int.cast_natCast]
  split_ifs with hnt
  · set d := t - n
    set l := d / 2
    have h2F1 :
        ordinaryHypergeometric (((n : ℂ) - (t : ℂ)) / 2) (((n : ℂ) - (t : ℂ)) / 2 + 1 / 2)
            ((n : ℂ) + 1) (c ^ 2) =
          ∑ k ∈ Finset.range (l + 1),
            ordinaryHypergeometricCoefficient (((n : ℂ) - (t : ℂ)) / 2)
              (((n : ℂ) - (t : ℂ)) / 2 + 1 / 2) ((n : ℂ) + 1) k * (c ^ 2) ^ k := by
      rw [ordinaryHypergeometric_eq_tsum]
      refine tsum_eq_sum fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      have hzero :
          ordinaryHypergeometricCoefficient (((n : ℂ) - (t : ℂ)) / 2)
            (((n : ℂ) - (t : ℂ)) / 2 + 1 / 2) ((n : ℂ) + 1) k = 0 := by
        rcases Nat.mod_two_eq_zero_or_one d with hmod | hmod
        · have hd_eq : t = n + 2 * l := by omega
          have ha : ((n : ℂ) - (t : ℂ)) / 2 = -(l : ℂ) := by rw [hd_eq]; push_cast; ring
          have h0 : (ascPochhammer ℂ k).eval (-(l : ℂ)) = 0 :=
            ascPochhammer_eval_neg_nat_of_lt (by omega)
          simp [ordinaryHypergeometricCoefficient, ha, h0]
        · have hd_eq : t = n + (2 * l + 1) := by omega
          have hb : ((n : ℂ) - (t : ℂ)) / 2 + 1 / 2 = -(l : ℂ) := by rw [hd_eq]; push_cast; ring
          have h0 : (ascPochhammer ℂ k).eval (-(l : ℂ)) = 0 :=
            ascPochhammer_eval_neg_nat_of_lt (by omega)
          simp only [ordinaryHypergeometricCoefficient]
          rw [hb, h0]
          simp
      rw [← ordinaryHypergeometricCoefficient, hzero, zero_smul]
    rw [neg_half_pow_mul_ascPochhammer_neg_nat hnt c, h2F1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : 2 * k ≤ d := by
      rw [Finset.mem_range] at hk; omega
    have hdup := ascPochhammer_eval_duplication ((n : ℂ) - (t : ℂ)) k
    have hnt_cast : (n : ℂ) - (t : ℂ) = -(d : ℂ) := by
      have : (t : ℂ) = (n : ℂ) + (d : ℂ) := by exact_mod_cast (show t = n + d by omega)
      rw [this]; ring
    rw [hnt_cast, ascPochhammer_eval_neg_nat_even hk_le] at hdup
    have hpoch_n := factorial_mul_ascPochhammer_nat n k
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hnk_ne : ((n + k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n + k).factorial_ne_zero
    have hdn_ne : ((t - n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (t - n).factorial_ne_zero
    have hdnk_ne : ((t - n - 2 * k)! : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (t - n - 2 * k).factorial_ne_zero
    have hpoch_ne : (ascPochhammer ℂ k).eval ((n : ℂ) + 1) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hpoch_n; exact hnk_ne hpoch_n.symm
    have h4 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    simp only [ordinaryHypergeometricCoefficient]
    have hdup' :
        (ascPochhammer ℂ k).eval ((-(d : ℂ)) / 2) *
            (ascPochhammer ℂ k).eval ((-(d : ℂ)) / 2 + 1 / 2) =
          ((d ! : ℂ) / ((d - 2 * k)! : ℂ)) / (4 : ℂ) ^ k := by
      rw [eq_div_iff h4, mul_comm _ ((4 : ℂ) ^ k), ← mul_assoc]; exact hdup
    have hpoch_n' :
        ((ascPochhammer ℂ k).eval ((n : ℂ) + 1))⁻¹ = (n ! : ℂ) / ((n + k)! : ℂ) := by
      rw [eq_div_iff hnk_ne, ← hpoch_n, mul_comm (n ! : ℂ), ← mul_assoc,
        inv_mul_cancel₀ hpoch_ne, one_mul]
    rw [hnt_cast, mul_assoc ((k ! : ℂ)⁻¹), hdup', hpoch_n', pow_add, pow_mul]
    dsimp only [d]
    field_simp [hk_ne, hn_ne, hnk_ne, hdn_ne, hdnk_ne, h4]
    rw [show (2 : ℂ) ^ 2 = 4 by norm_num, div_pow (c ^ 2) 4 k,
      mul_assoc _ (4 ^ k) ((c ^ 2) ^ k / 4 ^ k), mul_div_cancel₀ _ h4]
  · have htn : t < n := by omega
    rw [ascPochhammer_eval_neg_nat_of_lt htn]
    simp

lemma backDiscreteI_nat_succ_hasSum (n t : ℕ) {c : ℂ} (hc : ‖c‖ < 1) :
    HasSum
      (fun k : ℕ ↦
        (((t + n + 2 * k)! : ℂ) / ((k ! : ℂ) * ((n + k)! : ℂ) * (t ! : ℂ))) *
          (c / 2) ^ (n + 2 * k))
      (backDiscreteI n c (t + 1)) := by
  rw [backDiscreteI_def]
  have hc2 : ‖c ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg c) hc (by norm_num)
  rw [hypergeomHalfShift_eq_ordinaryHypergeometric n ((t : ℤ) + 1) hc2]
  have hsum := hasSum_ordinaryHypergeometric
    (((n : ℂ) + (((t : ℤ) + 1 : ℤ) : ℂ)) / 2)
    (((n : ℂ) + (((t : ℤ) + 1 : ℤ) : ℂ)) / 2 + 1 / 2)
    ((n : ℂ) + 1) hc2
  refine (hsum.mul_left
    ((c / 2) ^ n * (ascPochhammer ℂ n).eval (((t : ℤ) + 1 : ℤ) : ℂ) / (n ! : ℂ))).congr_fun
    fun k ↦ ?_
  have hpoch_t := factorial_mul_ascPochhammer_nat t n
  have hpoch_n := factorial_mul_ascPochhammer_nat n k
  have hpoch_tn :
      ((t + n)! : ℂ) * (ascPochhammer ℂ (2 * k)).eval ((t : ℂ) + (n : ℂ) + 1) =
        ((t + n + 2 * k)! : ℂ) := by
    simpa [Nat.cast_add, add_assoc] using factorial_mul_ascPochhammer_nat (t + n) (2 * k)
  have hdup := ascPochhammer_eval_duplication ((t : ℂ) + (n : ℂ) + 1) k
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have ht_ne : (t ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr t.factorial_ne_zero
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hnk_ne : ((n + k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n + k).factorial_ne_zero
  have htn_ne : ((t + n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (t + n).factorial_ne_zero
  have hpoch_n_ne : (ascPochhammer ℂ k).eval ((n : ℂ) + 1) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpoch_n; exact hnk_ne hpoch_n.symm
  have h4 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have harg1 : ((n : ℂ) + ((t : ℂ) + 1)) / 2 = ((t : ℂ) + (n : ℂ) + 1) / 2 := by ring
  have harg3 : (((t : ℤ) + 1 : ℤ) : ℂ) = (t : ℂ) + 1 := by push_cast; ring
  simp only [ordinaryHypergeometricCoefficient]
  rw [harg3, harg1]
  have hdup' :
      (ascPochhammer ℂ k).eval (((t : ℂ) + (n : ℂ) + 1) / 2) *
          (ascPochhammer ℂ k).eval (((t : ℂ) + (n : ℂ) + 1) / 2 + 1 / 2) =
        (ascPochhammer ℂ (2 * k)).eval ((t : ℂ) + (n : ℂ) + 1) / (4 : ℂ) ^ k := by
    rw [eq_div_iff h4, mul_comm _ ((4 : ℂ) ^ k), ← mul_assoc]; exact hdup
  have hpoch_t' : (ascPochhammer ℂ n).eval ((t : ℂ) + 1) = ((t + n)! : ℂ) / (t ! : ℂ) := by
    rw [eq_div_iff ht_ne, mul_comm, hpoch_t]
  have hpoch_n' : ((ascPochhammer ℂ k).eval ((n : ℂ) + 1))⁻¹ = (n ! : ℂ) / ((n + k)! : ℂ) := by
    rw [eq_div_iff hnk_ne, ← hpoch_n, mul_comm (n ! : ℂ), ← mul_assoc,
      inv_mul_cancel₀ hpoch_n_ne, one_mul]
  have hpoch_tn' :
      (ascPochhammer ℂ (2 * k)).eval ((t : ℂ) + (n : ℂ) + 1) =
        ((t + n + 2 * k)! : ℂ) / ((t + n)! : ℂ) := by
    rw [eq_div_iff htn_ne, mul_comm, hpoch_tn]
  rw [mul_assoc ((k ! : ℂ)⁻¹), hdup', hpoch_t', hpoch_n', hpoch_tn', pow_add, pow_mul]
  field_simp [hk_ne, ht_ne, hn_ne, hnk_ne, htn_ne, h4]
  rw [show (2 : ℂ) ^ 2 = 4 by norm_num, div_pow (c ^ 2) 4 k,
    mul_assoc _ ((c ^ 2) ^ k / 4 ^ k) (4 ^ k), div_mul_cancel₀ _ h4]

private lemma hasSum_centralBinom_mul (n : ℕ) {u : ℂ} (hu : ‖u‖ < 1 / 4) :
    HasSum (fun k : ℕ ↦ (((n + 2 * k).choose k : ℂ) * u ^ k))
      ((1 / Complex.sqrt (1 - 4 * u)) * (2 / (1 + Complex.sqrt (1 - 4 * u))) ^ n) := by
  have h4u : ‖4 * u‖ < 1 := by
    rw [norm_mul, Complex.norm_ofNat]; linarith
  have hsum := hasSum_ordinaryHypergeometric
    (((n : ℂ) + 1) / 2) (((n : ℂ) + 1) / 2 + 1 / 2) ((n : ℂ) + 1) h4u
  have hcoeff :
      (fun k : ℕ ↦
        ordinaryHypergeometricCoefficient (((n : ℂ) + 1) / 2)
          (((n : ℂ) + 1) / 2 + 1 / 2) ((n : ℂ) + 1) k * (4 * u) ^ k) =
      (fun k : ℕ ↦ ((n + 2 * k).choose k : ℂ) * u ^ k) := by
    ext k
    have hdup := ascPochhammer_eval_duplication ((n : ℂ) + 1) k
    have hpoch_n := factorial_mul_ascPochhammer_nat n k
    have hpoch_2k := factorial_mul_ascPochhammer_nat n (2 * k)
    have hch : ((n + 2 * k).choose k : ℂ) * (k ! : ℂ) * ((n + k)! : ℂ) = ((n + 2 * k)! : ℂ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + 2 * k by omega)
      have hsub : n + 2 * k - k = n + k := by omega
      rw [hsub] at hnat
      exact_mod_cast hnat
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hnk_ne : ((n + k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n + k).factorial_ne_zero
    have hpoch_ne : (ascPochhammer ℂ k).eval ((n : ℂ) + 1) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hpoch_n; exact hnk_ne hpoch_n.symm
    have h4 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    simp only [ordinaryHypergeometricCoefficient]
    rw [mul_pow]
    have hdup' :
        (ascPochhammer ℂ k).eval (((n : ℂ) + 1) / 2) *
            (ascPochhammer ℂ k).eval (((n : ℂ) + 1) / 2 + 1 / 2) =
          (ascPochhammer ℂ (2 * k)).eval ((n : ℂ) + 1) / (4 : ℂ) ^ k := by
      rw [eq_div_iff h4, mul_comm _ ((4 : ℂ) ^ k), ← mul_assoc]; exact hdup
    have hpoch_n' : ((ascPochhammer ℂ k).eval ((n : ℂ) + 1))⁻¹ = (n ! : ℂ) / ((n + k)! : ℂ) := by
      rw [eq_div_iff hnk_ne, ← hpoch_n, mul_comm (n ! : ℂ), ← mul_assoc,
        inv_mul_cancel₀ hpoch_ne, one_mul]
    have hpoch_2k' :
        (ascPochhammer ℂ (2 * k)).eval ((n : ℂ) + 1) = ((n + 2 * k)! : ℂ) / (n ! : ℂ) := by
      rw [eq_div_iff hn_ne, mul_comm, hpoch_2k]
    have hch' :
        ((n + 2 * k).choose k : ℂ) = ((n + 2 * k)! : ℂ) / ((k ! : ℂ) * ((n + k)! : ℂ)) := by
      rw [eq_div_iff (mul_ne_zero hk_ne hnk_ne), ← mul_assoc]; exact hch
    rw [mul_assoc ((k ! : ℂ)⁻¹), hdup', hpoch_n', hpoch_2k', hch']
    field_simp [hk_ne, hn_ne, hnk_ne, h4]
  rw [hcoeff] at hsum
  convert hsum using 1
  have hh := hypergeomHalfShift_eq_ordinaryHypergeometric n 1 h4u
  simp only [Int.cast_one] at hh
  rw [← hh, hypergeomHalfShift_def, quadraticHypergeom_def]
  simp only [Int.cast_one]
  set s := Complex.sqrt (1 - 4 * u)
  have hslit : 1 - 4 * u ∈ slitPlane := Complex.slitPlane_one_sub_of_norm_lt_one h4u
  have hs_pos : 0 < s.re := (Complex.sqrt_re_pos_iff _).mpr hslit
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hs_pos; exact lt_irrefl 0 hs_pos
  have h1s_ne : 1 + s ≠ 0 := by
    intro h0; have hre : (1 + s).re = 0 := by rw [h0, zero_re]
    simp only [add_re, one_re] at hre; linarith
  have hzeta_norm : ‖(1 - s) / (1 + s)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr h1s_ne),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, one_re, one_im, zero_sub, zero_add]
    nlinarith
  have h2F1_geom :
      ordinaryHypergeometric (2 * (((n : ℂ) + 1) / 2))
          (2 * (((n : ℂ) + 1) / 2) - ((n : ℂ) + 1) + 1) ((n : ℂ) + 1) ((1 - s) / (1 + s)) =
        (1 - (1 - s) / (1 + s))⁻¹ := by
    have hg := hasSum_geometric_of_norm_lt_one hzeta_norm
    have hg' := hasSum_ordinaryHypergeometric (2 * (((n : ℂ) + 1) / 2))
      (2 * (((n : ℂ) + 1) / 2) - ((n : ℂ) + 1) + 1) ((n : ℂ) + 1) hzeta_norm
    have hterm :
        (fun k : ℕ ↦
          ordinaryHypergeometricCoefficient (2 * (((n : ℂ) + 1) / 2))
            (2 * (((n : ℂ) + 1) / 2) - ((n : ℂ) + 1) + 1) ((n : ℂ) + 1) k *
            ((1 - s) / (1 + s)) ^ k) =
        fun k : ℕ ↦ ((1 - s) / (1 + s)) ^ k := by
      ext k
      have he1 : 2 * (((n : ℂ) + 1) / 2) = (n : ℂ) + 1 := by ring
      have he2 : (n : ℂ) + 1 - ((n : ℂ) + 1) + 1 = 1 := by ring
      simp only [ordinaryHypergeometricCoefficient, he1]
      rw [he2]
      have hpoch1 : (ascPochhammer ℂ k).eval (1 : ℂ) = (k ! : ℂ) := by simp
      have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hpoch_n : (n ! : ℂ) * (ascPochhammer ℂ k).eval ((n : ℂ) + 1) = ((n + k)! : ℂ) :=
        factorial_mul_ascPochhammer_nat n k
      have hnk_ne : ((n + k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n + k).factorial_ne_zero
      have hpoch_ne : (ascPochhammer ℂ k).eval ((n : ℂ) + 1) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hpoch_n; exact hnk_ne hpoch_n.symm
      rw [hpoch1]
      field_simp [hk_ne, hpoch_ne]
    rw [hterm] at hg'
    exact hg'.unique hg
  rw [h2F1_geom]
  have hexp : -2 * (((n : ℂ) + 1) / 2) = -((n + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [hexp, cpow_neg, cpow_natCast, one_sub_div h1s_ne]
  have hsub : 1 + s - (1 - s) = 2 * s := by ring
  rw [hsub, inv_div, div_pow, pow_succ]
  field_simp [hs_ne, h1s_ne]
  rw [← mul_pow]
  congr 1
  ring

private lemma summable_norm_double_binomial (n : ℕ) {b w : ℂ} (hbw : ‖b‖ < 1 - ‖w‖) :
    Summable (fun p : ℕ × ℕ ↦
      ‖(((n + 2 * p.1 + p.2)! : ℂ) /
          ((p.1 ! : ℂ) * ((n + p.1)! : ℂ) * (p.2 ! : ℂ))) *
        (b / 2) ^ (n + 2 * p.1) * w ^ p.2‖) := by
  have hb_nonneg : 0 ≤ ‖b‖ := norm_nonneg b
  have hw_nonneg : 0 ≤ ‖w‖ := norm_nonneg w
  have hw1 : ‖w‖ < 1 := by linarith
  have h1w_sub_pos : 0 < 1 - ‖w‖ := by linarith
  have hq_lt : (‖b‖ / (2 * (1 - ‖w‖))) ^ 2 < 1 / 4 := by
    have hdiv : ‖b‖ / (2 * (1 - ‖w‖)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hnonneg : 0 ≤ ‖b‖ / (2 * (1 - ‖w‖)) := div_nonneg hb_nonneg (by positivity)
    nlinarith
  have hpoch_cast :
      ∀ k m : ℕ,
        (ascPochhammer ℂ m).eval ((n + 2 * k + 1 : ℕ) : ℂ) =
          Complex.ofReal ((ascPochhammer ℝ m).eval ((n + 2 * k + 1 : ℕ) : ℝ)) := fun k m ↦ by
    have ha_eq : ((n + 2 * k + 1 : ℕ) : ℂ) = Complex.ofReal ((n + 2 * k + 1 : ℕ) : ℝ) := by simp
    generalize ((n + 2 * k + 1 : ℕ) : ℂ) = a at ha_eq ⊢
    generalize ((n + 2 * k + 1 : ℕ) : ℝ) = aR at ha_eq ⊢
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_natCast]
      rw [ih, ha_eq]
  rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
  have hinner : ∀ k : ℕ, Summable (fun m : ℕ ↦
      ‖(((n + 2 * k + m)! : ℂ) /
          ((k ! : ℂ) * ((n + k)! : ℂ) * (m ! : ℂ))) *
        (b / 2) ^ (n + 2 * k) * w ^ m‖) := fun k ↦ by
    have hneg := Complex.hasSum_one_sub_cpow_neg ((n + 2 * k + 1 : ℕ) : ℂ)
      (w := (‖w‖ : ℂ)) (by simpa using hw1)
    refine (hneg.summable.norm.mul_left
      (‖(b / 2) ^ (n + 2 * k)‖ *
        (((n + 2 * k)! : ℝ) / ((k ! : ℝ) * ((n + k)! : ℝ))))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hpoch_real :
        (((n + 2 * k)! : ℝ)) * (ascPochhammer ℝ m).eval ((n + 2 * k + 1 : ℕ) : ℝ) =
          ((n + 2 * k + m)! : ℝ) := by
      simpa [Nat.cast_add, add_assoc] using factorial_mul_ascPochhammer_real (n + 2 * k) m
    have hpoch_nonneg : 0 ≤ (ascPochhammer ℝ m).eval ((n + 2 * k + 1 : ℕ) : ℝ) :=
      (ascPochhammer_pos m ((n + 2 * k + 1 : ℕ) : ℝ) (by positivity)).le
    have hterm_eq :
        ‖(ascPochhammer ℂ m).eval ((n + 2 * k + 1 : ℕ) : ℂ) / (m ! : ℂ) * (‖w‖ : ℂ) ^ m‖ =
          (ascPochhammer ℝ m).eval ((n + 2 * k + 1 : ℕ) : ℝ) / (m ! : ℝ) * ‖w‖ ^ m := by
      rw [hpoch_cast k m, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
        Complex.norm_natCast, Real.norm_eq_abs, abs_of_nonneg hpoch_nonneg,
        Real.norm_eq_abs, abs_of_nonneg hw_nonneg]
    rw [hterm_eq, norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_pow,
      Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hnk_ne : ((n + k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n + k).factorial_ne_zero
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have h1 :
        ((n + 2 * k + m)! : ℝ) / ((k ! : ℝ) * ((n + k)! : ℝ) * (m ! : ℝ)) =
          (((n + 2 * k)! : ℝ) / ((k ! : ℝ) * ((n + k)! : ℝ))) *
            ((ascPochhammer ℝ m).eval ((n + 2 * k + 1 : ℕ) : ℝ) / (m ! : ℝ)) := by
      rw [← hpoch_real]; field_simp [hk_ne, hnk_ne, hm_ne]
    rw [h1]
    exact le_of_eq (by ring)
  refine ⟨by simpa using hinner, ?_⟩
  have hcb := hasSum_centralBinom_mul n
    (u := (((‖b‖ / (2 * (1 - ‖w‖))) ^ 2 : ℝ) : ℂ))
    (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hq_lt)
  refine (hcb.summable.norm.mul_left
    ((1 - ‖w‖)⁻¹ * (‖b‖ / (2 * (1 - ‖w‖))) ^ n)).of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hinner_val :
      HasSum (fun m : ℕ ↦
          ‖(((n + 2 * k + m)! : ℂ) /
              ((k ! : ℂ) * ((n + k)! : ℂ) * (m ! : ℂ))) *
            (b / 2) ^ (n + 2 * k) * w ^ m‖)
        (‖(b / 2) ^ (n + 2 * k)‖ *
          (((n + 2 * k)! : ℝ) / ((k ! : ℝ) * ((n + k)! : ℝ))) *
          (1 - ‖w‖) ^ (-(n + 2 * k + 1 : ℤ))) := by
    have hneg := Complex.hasSum_one_sub_cpow_neg ((n + 2 * k + 1 : ℕ) : ℂ)
      (w := (‖w‖ : ℂ)) (by simpa using hw1)
    have hneg_re := Complex.reCLM.hasSum hneg
    have hcpow_re :
        (((1 - (‖w‖ : ℂ)) ^ (-((n + 2 * k + 1 : ℕ) : ℂ)))).re =
          (1 - ‖w‖) ^ (-(n + 2 * k + 1 : ℤ)) := by
      have h1 : (1 - (‖w‖ : ℂ)) = ((1 - ‖w‖ : ℝ) : ℂ) := by push_cast; rfl
      have h2 : (-((n + 2 * k + 1 : ℕ) : ℂ)) = (((-(n + 2 * k + 1 : ℤ) : ℤ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, h2, ← Complex.ofReal_cpow (by linarith), Complex.ofReal_re, Real.rpow_intCast]
    rw [Complex.reCLM_apply, hcpow_re] at hneg_re
    refine (hneg_re.mul_left
      (‖(b / 2) ^ (n + 2 * k)‖ *
        (((n + 2 * k)! : ℝ) / ((k ! : ℝ) * ((n + k)! : ℝ))))).congr_fun fun m ↦ ?_
    have hpoch_real :
        (((n + 2 * k)! : ℝ)) * (ascPochhammer ℝ m).eval ((n + 2 * k + 1 : ℕ) : ℝ) =
          ((n + 2 * k + m)! : ℝ) := by
      simpa [Nat.cast_add, add_assoc] using factorial_mul_ascPochhammer_real (n + 2 * k) m
    have hre_term :
        (((ascPochhammer ℂ m).eval ((n + 2 * k + 1 : ℕ) : ℂ) / (m ! : ℂ) * (‖w‖ : ℂ) ^ m)).re =
          (ascPochhammer ℝ m).eval ((n + 2 * k + 1 : ℕ) : ℝ) / (m ! : ℝ) * ‖w‖ ^ m := by
      rw [hpoch_cast k m]; norm_cast
    rw [Complex.reCLM_apply, hre_term, norm_mul, norm_mul, norm_div, norm_mul, norm_mul,
      norm_pow, norm_pow,
      Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hnk_ne : ((n + k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n + k).factorial_ne_zero
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have h1 :
        ((n + 2 * k + m)! : ℝ) / ((k ! : ℝ) * ((n + k)! : ℝ) * (m ! : ℝ)) =
          (((n + 2 * k)! : ℝ) / ((k ! : ℝ) * ((n + k)! : ℝ))) *
            ((ascPochhammer ℝ m).eval ((n + 2 * k + 1 : ℕ) : ℝ) / (m ! : ℝ)) := by
      rw [← hpoch_real]; field_simp [hk_ne, hnk_ne, hm_ne]
    rw [h1]; ring
  rw [hinner_val.tsum_eq]
  have hch : (((n + 2 * k).choose k : ℝ)) =
      ((n + 2 * k)! : ℝ) / ((k ! : ℝ) * ((n + k)! : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + 2 * k by omega)
    have hsub : n + 2 * k - k = n + k := by omega
    rw [hsub] at hnat
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hnk_ne : ((n + k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n + k).factorial_ne_zero
    rw [eq_div_iff (mul_ne_zero hk_ne hnk_ne), ← mul_assoc]
    exact_mod_cast hnat
  have hcb_norm :
      ‖(((n + 2 * k).choose k : ℂ) *
          (((‖b‖ / (2 * (1 - ‖w‖))) ^ 2 : ℝ) : ℂ) ^ k)‖ =
        ((n + 2 * k).choose k : ℝ) * ((‖b‖ / (2 * (1 - ‖w‖))) ^ 2) ^ k := by
    rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
  have hexp : -(n + 2 * k + 1 : ℤ) = -((n + 2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hcb_norm, hch, norm_pow, norm_div, Complex.norm_ofNat, hexp,
    zpow_neg, zpow_natCast, ← pow_mul, pow_add _ n (2 * k), pow_succ', pow_add _ n (2 * k),
    div_pow, div_pow]
  field_simp [h1w_sub_pos.ne', show (2 * (1 - ‖w‖) : ℝ) ≠ 0 by positivity]
  rw [div_pow ‖b‖ ((1 - ‖w‖) * 2) n, div_pow ‖b‖ ((1 - ‖w‖) * 2) (2 * k)]
  field_simp [show ((1 - ‖w‖) * 2 : ℝ) ≠ 0 by positivity]
  rw [mul_pow, mul_pow]
  exact le_of_eq (by ring)

private lemma real_disk_sqrt_re_pos {Are Aim Sre Sim r R q : ℝ}
    (hr_lt1 : r < 1) (hq_nonneg : 0 ≤ q) (hq_lt1 : q < 1)
    (hAre_pos : 0 < Are) (hSre_pos : 0 < Sre)
    (hq_bound : q * R ^ 2 < (1 - r) ^ 2)
    (hR2_eq : R ^ 2 = Are ^ 2 + Aim ^ 2)
    (hr2_eq : r ^ 2 = (1 - Are) ^ 2 + Aim ^ 2)
    (hAre_ge : 1 - r ≤ Are)
    (hSim2 : Sim ^ 2 ≤ q) (hSre2 : 1 - q ≤ Sre ^ 2) :
    0 < Are * Sre - Aim * Sim := by
  by_cases him_sign : Aim * Sim ≤ 0
  · linarith [mul_pos hAre_pos hSre_pos]
  · push Not at him_sign
    have hAim2 : Aim ^ 2 = (Are + r - 1) * (1 + r - Are) := by nlinarith
    have hR2_sub : R ^ 2 - (1 - r) ^ 2 = 2 * (Are + r - 1) := by nlinarith
    have h1 : Sim ^ 2 * (1 - q) ≤ q * Sre ^ 2 := by nlinarith
    have h2 : 2 * (Are + r - 1) * q < (1 - r) ^ 2 * (1 - q) := by
      have h2a : (R ^ 2 - (1 - r) ^ 2) * q < (1 - r) ^ 2 * (1 - q) := by linarith
      rw [hR2_sub] at h2a
      exact h2a
    have h3 : Aim ^ 2 * (1 - r) ^ 2 ≤ 2 * (Are + r - 1) * Are ^ 2 := by
      have hfac : 1 + r - Are ≤ 2 := by linarith
      have hpos1 : 0 ≤ Are + r - 1 := by linarith
      have hAim2_le : Aim ^ 2 ≤ 2 * (Are + r - 1) := by
        rw [hAim2, mul_comm]; exact mul_le_mul_of_nonneg_right hfac hpos1
      have hpos3 : (1 - r) ^ 2 ≤ Are ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (by linarith), abs_of_pos hAre_pos]; exact hAre_ge)
      exact mul_le_mul hAim2_le hpos3 (sq_nonneg _) (by positivity)
    have hsq_strict : Aim ^ 2 * Sim ^ 2 < Are ^ 2 * Sre ^ 2 := by
      have h1q_pos : 0 < 1 - q := by linarith
      have h1r_ne : 1 - r ≠ 0 := by linarith
      have h1r_pos : 0 < (1 - r) ^ 2 := sq_pos_of_ne_zero h1r_ne
      by_cases hAr : Are + r - 1 = 0
      · rw [hAr, zero_mul] at hAim2
        rw [hAim2, zero_mul]
        exact mul_pos (sq_pos_of_pos hAre_pos) (sq_pos_of_pos hSre_pos)
      · have hstep1 :
            (Aim ^ 2 * Sim ^ 2) * ((1 - q) * (1 - r) ^ 2) ≤
              (Aim ^ 2 * (1 - r) ^ 2) * (q * Sre ^ 2) := by
          calc
            (Aim ^ 2 * Sim ^ 2) * ((1 - q) * (1 - r) ^ 2) =
                (Aim ^ 2 * (1 - r) ^ 2) * (Sim ^ 2 * (1 - q)) := by ring
            _ ≤ (Aim ^ 2 * (1 - r) ^ 2) * (q * Sre ^ 2) := by gcongr
        have hstep2 :
            (Aim ^ 2 * (1 - r) ^ 2) * (q * Sre ^ 2) ≤
              (2 * (Are + r - 1) * Are ^ 2) * (q * Sre ^ 2) := by gcongr
        have hstep3 :
            (2 * (Are + r - 1) * Are ^ 2) * (q * Sre ^ 2) <
              ((1 - r) ^ 2 * (1 - q)) * (Are ^ 2 * Sre ^ 2) := by
          have hSre2_pos : 0 < Sre ^ 2 := sq_pos_of_pos hSre_pos
          have hAre2_pos : 0 < Are ^ 2 := sq_pos_of_pos hAre_pos
          calc
            (2 * (Are + r - 1) * Are ^ 2) * (q * Sre ^ 2) =
                (2 * (Are + r - 1) * q) * (Are ^ 2 * Sre ^ 2) := by ring
            _ < ((1 - r) ^ 2 * (1 - q)) * (Are ^ 2 * Sre ^ 2) := by gcongr
        have hcomb :
            (Aim ^ 2 * Sim ^ 2) * ((1 - q) * (1 - r) ^ 2) <
              (Are ^ 2 * Sre ^ 2) * ((1 - q) * (1 - r) ^ 2) := by linarith
        exact lt_of_mul_lt_mul_right hcomb (mul_nonneg h1q_pos.le h1r_pos.le)
    have hsq' : (Aim * Sim) ^ 2 < (Are * Sre) ^ 2 := by
      have hl : (Aim * Sim) ^ 2 = Aim ^ 2 * Sim ^ 2 := by ring
      have hr : (Are * Sre) ^ 2 = Are ^ 2 * Sre ^ 2 := by ring
      linarith
    have hlt := (sq_lt_sq₀ him_sign.le (mul_pos hAre_pos hSre_pos).le).mp hsq'
    linarith

private lemma sqrt_one_sub_sq_sub_eq {b w : ℂ} (hbw : ‖b‖ < 1 - ‖w‖) :
    Complex.sqrt ((1 - w) ^ 2 - b ^ 2) = (1 - w) * Complex.sqrt (1 - b ^ 2 / (1 - w) ^ 2) := by
  have hb_nonneg : 0 ≤ ‖b‖ := norm_nonneg b
  have hw1 : ‖w‖ < 1 := by linarith
  have h1w_re : 0 < (1 - w).re := Complex.re_one_sub_pos_of_norm_lt_one hw1
  have h1w_ne : 1 - w ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at h1w_re; exact lt_irrefl 0 h1w_re
  have h1w_ge : 1 - ‖w‖ ≤ ‖1 - w‖ := by simpa using norm_sub_norm_le (1 : ℂ) w
  have h1w_pos : 0 < ‖1 - w‖ := norm_pos_iff.mpr h1w_ne
  set u := b ^ 2 / (1 - w) ^ 2
  have hu_norm : ‖u‖ < 1 := by
    dsimp only [u]
    rw [norm_div, norm_pow, norm_pow, ← div_pow]
    have hlt : ‖b‖ / ‖1 - w‖ < 1 :=
      (div_lt_one h1w_pos).mpr (lt_of_lt_of_le hbw h1w_ge)
    exact pow_lt_one₀ (div_nonneg hb_nonneg h1w_pos.le) hlt (by norm_num)
  set S := Complex.sqrt (1 - u)
  have hS_sq : S ^ 2 = 1 - u := Complex.sq_sqrt (1 - u)
  have hS_re : 0 < S.re :=
    (Complex.sqrt_re_pos_iff _).mpr (Complex.slitPlane_one_sub_of_norm_lt_one hu_norm)
  refine complex_sqrt_eq_of_sq_eq ?_ (Or.inl ?_)
  · rw [mul_pow, hS_sq]
    dsimp only [u]
    field_simp [h1w_ne]
  · have hprod_re : ((1 - w) * S).re = (1 - w).re * S.re - (1 - w).im * S.im := by
      simp [mul_re]
    rw [hprod_re]
    set A := 1 - w
    set r := ‖w‖
    set R := ‖A‖
    set q := ‖u‖
    have hq_nonneg : 0 ≤ q := norm_nonneg _
    have hq_lt1 : q < 1 := hu_norm
    have hq_bound : q * R ^ 2 < (1 - r) ^ 2 := by
      have hq_eq : q * R ^ 2 = ‖b‖ ^ 2 := by
        dsimp only [q, R, u]
        rw [norm_div, norm_pow, norm_pow,
          div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h1w_ne))]
      rw [hq_eq]; nlinarith
    have hR2_eq : R ^ 2 = A.re ^ 2 + A.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hw2_eq : r ^ 2 = (1 - A.re) ^ 2 + A.im ^ 2 := by
      have hwA : w = 1 - A := by dsimp only [A]; ring
      rw [show r ^ 2 = Complex.normSq w from (Complex.normSq_eq_norm_sq w).symm, hwA,
        Complex.normSq_apply]
      simp [sub_re, sub_im]; ring
    have hAre_ge : 1 - r ≤ A.re := by
      have hre := Complex.re_le_norm w; simp only [A, sub_re, one_re]; linarith
    have hS_normSq : S.re ^ 2 + S.im ^ 2 = ‖S ^ 2‖ := by
      rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hS_sq_re : S.re ^ 2 - S.im ^ 2 = (S ^ 2).re := by simp [sq, mul_re]
    have hS_norm_le : ‖S ^ 2‖ ≤ 1 + q := by
      rw [hS_sq]; simpa [q] using norm_sub_le (1 : ℂ) u
    have hS_re_ge : 1 - q ≤ (S ^ 2).re := by
      rw [hS_sq]; have h1 := Complex.re_le_norm u
      simp only [sub_re, one_re]; linarith
    have hSim2 : S.im ^ 2 ≤ q := by linarith
    have hSre2 : 1 - q ≤ S.re ^ 2 := by linarith [sq_nonneg S.im]
    exact real_disk_sqrt_re_pos hw1 hq_nonneg hq_lt1 h1w_re hS_re
      hq_bound hR2_eq hw2_eq hAre_ge hSim2 hSre2

/-- Double-binomial generating series identity on `‖b‖ < 1 - ‖w‖`. -/
theorem hasSum_double_binomial (n : ℕ) {b w : ℂ} (hb0 : b ≠ 0) (hbw : ‖b‖ < 1 - ‖w‖) :
    HasSum
      (fun p : ℕ × ℕ ↦
        (((n + 2 * p.1 + p.2)! : ℂ) /
            ((p.1 ! : ℂ) * ((n + p.1)! : ℂ) * (p.2 ! : ℂ))) *
          (b / 2) ^ (n + 2 * p.1) * w ^ p.2)
      ((1 / Complex.sqrt ((1 - w) ^ 2 - b ^ 2)) *
        ((1 - w - Complex.sqrt ((1 - w) ^ 2 - b ^ 2)) / b) ^ n) := by
  have hb_nonneg : 0 ≤ ‖b‖ := norm_nonneg b
  have hw1 : ‖w‖ < 1 := by linarith
  have h1w_re : 0 < (1 - w).re := Complex.re_one_sub_pos_of_norm_lt_one hw1
  have h1w_ne : 1 - w ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at h1w_re; exact lt_irrefl 0 h1w_re
  let H : ℕ × ℕ → ℂ := fun p ↦
    (((n + 2 * p.1 + p.2)! : ℂ) /
        ((p.1 ! : ℂ) * ((n + p.1)! : ℂ) * (p.2 ! : ℂ))) *
      (b / 2) ^ (n + 2 * p.1) * w ^ p.2
  have hsumm_norm : Summable (fun p : ℕ × ℕ ↦ ‖H p‖) := summable_norm_double_binomial n hbw
  set u := b ^ 2 / (4 * (1 - w) ^ 2)
  have h1w_ge : 1 - ‖w‖ ≤ ‖1 - w‖ := by simpa using norm_sub_norm_le (1 : ℂ) w
  have h1w_pos : 0 < ‖1 - w‖ := norm_pos_iff.mpr h1w_ne
  have h4u_eq : 4 * u = b ^ 2 / (1 - w) ^ 2 := by
    dsimp only [u]; field_simp [h1w_ne]
  have h4u_norm : ‖4 * u‖ < 1 := by
    rw [h4u_eq, norm_div, norm_pow, norm_pow, ← div_pow]
    have hlt : ‖b‖ / ‖1 - w‖ < 1 :=
      (div_lt_one h1w_pos).mpr (lt_of_lt_of_le hbw h1w_ge)
    exact pow_lt_one₀ (div_nonneg hb_nonneg h1w_pos.le) hlt (by norm_num)
  have hu_norm : ‖u‖ < 1 / 4 := by
    have : ‖4 * u‖ = 4 * ‖u‖ := by rw [norm_mul, Complex.norm_ofNat]
    linarith
  have hinner_k :
      ∀ k : ℕ,
        HasSum (fun m : ℕ ↦ H (k, m))
          (((1 - w)⁻¹ * (b / (2 * (1 - w))) ^ n) *
            (((n + 2 * k).choose k : ℂ) * u ^ k)) := fun k ↦ by
    have hneg := Complex.hasSum_one_sub_cpow_neg ((n + 2 * k + 1 : ℕ) : ℂ) hw1
    convert hneg.mul_left
      (((n + 2 * k)! : ℂ) / ((k ! : ℂ) * ((n + k)! : ℂ)) * (b / 2) ^ (n + 2 * k)) using 1
    · ext m
      have hpoch := factorial_mul_ascPochhammer_nat (n + 2 * k) m
      have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hnk_ne : ((n + k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n + k).factorial_ne_zero
      have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have htn_ne : ((n + 2 * k)! : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (n + 2 * k).factorial_ne_zero
      have hpoch' :
          (ascPochhammer ℂ m).eval ((n + 2 * k + 1 : ℕ) : ℂ) =
            ((n + 2 * k + m)! : ℂ) / ((n + 2 * k)! : ℂ) := by
        rw [eq_div_iff htn_ne, mul_comm]
        simpa [Nat.cast_add, add_assoc] using hpoch
      dsimp only [H]
      rw [hpoch']
      field_simp [hk_ne, hnk_ne, hm_ne, htn_ne]
    · have hch : (((n + 2 * k).choose k : ℂ)) =
          ((n + 2 * k)! : ℂ) / ((k ! : ℂ) * ((n + k)! : ℂ)) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + 2 * k by omega)
        have hsub : n + 2 * k - k = n + k := by omega
        rw [hsub] at hnat
        have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        have hnk_ne : ((n + k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n + k).factorial_ne_zero
        rw [eq_div_iff (mul_ne_zero hk_ne hnk_ne), ← mul_assoc]
        exact_mod_cast hnat
      rw [cpow_neg, cpow_natCast, hch]
      dsimp only [u]
      have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hnk_ne : ((n + k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n + k).factorial_ne_zero
      have h4 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      rw [pow_add (b / 2) n (2 * k), pow_add (1 - w) (n + 2 * k) 1, pow_one,
        pow_add (1 - w) n (2 * k), pow_mul, pow_mul, div_pow, div_pow, div_pow, mul_pow]
      field_simp [hk_ne, hnk_ne, h1w_ne]
      rw [div_pow, mul_pow]
      field_simp [h4]
      ring
  have houter :=
    (hasSum_centralBinom_mul n hu_norm).mul_left ((1 - w)⁻¹ * (b / (2 * (1 - w))) ^ n)
  have hH_hasSum :
      HasSum H
        (((1 - w)⁻¹ * (b / (2 * (1 - w))) ^ n) *
          ((1 / Complex.sqrt (1 - 4 * u)) * (2 / (1 + Complex.sqrt (1 - 4 * u))) ^ n)) := by
    have hsigma := HasSum.sigma_of_hasSum houter hinner_k
      ((Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr hsumm_norm.of_norm)
    exact (Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mp hsigma
  convert hH_hasSum using 1
  set S := Complex.sqrt (1 - 4 * u)
  have hS_sq : S ^ 2 = 1 - 4 * u := Complex.sq_sqrt (1 - 4 * u)
  have hS_re : 0 < S.re :=
    (Complex.sqrt_re_pos_iff _).mpr (Complex.slitPlane_one_sub_of_norm_lt_one h4u_norm)
  have hS_ne : S ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hS_re; exact lt_irrefl 0 hS_re
  have h1S_ne : 1 + S ≠ 0 := by
    intro h0; have hre : (1 + S).re = 0 := by rw [h0, zero_re]
    simp only [add_re, one_re] at hre; linarith
  have hsqrt_rel : Complex.sqrt ((1 - w) ^ 2 - b ^ 2) = (1 - w) * S := by
    rw [sqrt_one_sub_sq_sub_eq hbw, ← h4u_eq]
  have hbase_eq :
      (1 - w - (1 - w) * S) / b = (b / (2 * (1 - w))) * (2 / (1 + S)) := by
    have hdiff : 4 * u = (1 - S) * (1 + S) := by linear_combination hS_sq
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (two_ne_zero (α := ℂ)) h1w_ne)
      (mul_ne_zero h1S_ne hb0))
    symm
    calc
      2 * (1 - w) * ((1 + S) * b) * ((b / (2 * (1 - w))) * (2 / (1 + S))) = 2 * b ^ 2 := by
        field_simp [h1w_ne, h1S_ne, hb0]
      _ = 2 * ((1 - w) ^ 2 * (4 * u)) := by rw [h4u_eq]; field_simp [h1w_ne]
      _ = 2 * ((1 - w) ^ 2 * ((1 - S) * (1 + S))) := by rw [hdiff]
      _ = 2 * (1 - w) * ((1 + S) * b) * ((1 - w - (1 - w) * S) / b) := by
        field_simp [hb0]
  rw [hsqrt_rel]
  change (1 / ((1 - w) * S)) * ((1 - w - (1 - w) * S) / b) ^ n =
    ((1 - w)⁻¹ * (b / (2 * (1 - w))) ^ n) * ((1 / S) * (2 / (1 + S)) ^ n)
  calc
    (1 / ((1 - w) * S)) * ((1 - w - (1 - w) * S) / b) ^ n =
        ((1 - w)⁻¹ * (1 / S)) * ((b / (2 * (1 - w))) * (2 / (1 + S))) ^ n := by
      rw [hbase_eq]; field_simp [h1w_ne, hS_ne]
    _ = ((1 - w)⁻¹ * (b / (2 * (1 - w))) ^ n) * ((1 / S) * (2 / (1 + S)) ^ n) := by
      rw [mul_pow]; ring

/-- Exact principal-branch division identity $\sqrt{X} / u = \sqrt{X / u^2}$ when
$\mathrm{Re}(\sqrt{X} / u) > 0$. -/
theorem sqrt_div_eq_of_re_pos {X u : ℂ} (hre : 0 < (Complex.sqrt X / u).re) :
    Complex.sqrt X / u = Complex.sqrt (X / u ^ 2) :=
  (complex_sqrt_eq_of_sq_eq (by rw [div_pow, Complex.sq_sqrt]) (Or.inl hre)).symm

/-- Opposite-sign principal-branch identity $\sqrt{X / u^2} = -(\sqrt{X} / u)$ when
$\mathrm{Re}(\sqrt{X} / u) < 0$. -/
theorem sqrt_div_eq_neg_of_re_neg {X u : ℂ} (hre : (Complex.sqrt X / u).re < 0) :
    Complex.sqrt (X / u ^ 2) = -(Complex.sqrt X / u) :=
  complex_sqrt_eq_of_sq_eq (by rw [neg_sq, div_pow, Complex.sq_sqrt])
    (Or.inl (by rw [neg_re]; linarith))

/-- Core right-half-plane inner-product inequality: if $|d.\mathrm{re}| < u.\mathrm{re}$, then
$u^2 - d^2 \in \mathrm{slitPlane}$ and
$0 < u.\mathrm{re}\,S.\mathrm{re} + u.\mathrm{im}\,S.\mathrm{im}$ for $S = \sqrt{u^2 - d^2}$. -/
theorem re_mul_sqrt_sub_sq_pos {d u : ℂ} (hre : |d.re| < u.re) :
    u ^ 2 - d ^ 2 ∈ slitPlane ∧
      0 < u.re * (Complex.sqrt (u ^ 2 - d ^ 2)).re +
        u.im * (Complex.sqrt (u ^ 2 - d ^ 2)).im := by
  have hu_re : 0 < u.re := lt_of_le_of_lt (abs_nonneg d.re) hre
  have hslit : u ^ 2 - d ^ 2 ∈ slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr ?_
    by_cases him : (u ^ 2 - d ^ 2).im = 0
    · left
      have him' : u.re * u.im = d.re * d.im := by
        simp only [sub_im, sq, mul_im] at him; linarith
      have hu_re_ne : u.re ≠ 0 := hu_re.ne'
      have huim : u.im = d.re * d.im / u.re := by
        rw [eq_div_iff hu_re_ne, mul_comm]; exact him'
      have hre_calc :
          (u ^ 2 - d ^ 2).re = (u.re ^ 2 - d.re ^ 2) * (1 + (d.im / u.re) ^ 2) := by
        simp only [sub_re, sq, mul_re]; rw [huim]; field_simp [hu_re_ne]; ring
      rw [hre_calc]
      have h1 : 0 < u.re ^ 2 - d.re ^ 2 := by
        have habs : d.re ^ 2 < u.re ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hu_re])
        linarith
      positivity
    · exact Or.inr him
  refine ⟨hslit, ?_⟩
  set S := Complex.sqrt (u ^ 2 - d ^ 2)
  have hS_sq : S ^ 2 = u ^ 2 - d ^ 2 := Complex.sq_sqrt (u ^ 2 - d ^ 2)
  have hS_re : 0 < S.re := (Complex.sqrt_re_pos_iff _).mpr hslit
  have hX : S.re ^ 2 - S.im ^ 2 = u.re ^ 2 - u.im ^ 2 - d.re ^ 2 + d.im ^ 2 := by
    have h1 := congrArg Complex.re hS_sq; simp only [sq, sub_re, mul_re] at h1; linarith
  have hY : S.re * S.im = u.re * u.im - d.re * d.im := by
    have h1 := congrArg Complex.im hS_sq; simp only [sq, sub_im, mul_im] at h1; linarith
  have hdre_sq : d.re ^ 2 < u.re ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hu_re])
  by_contra hle
  push Not at hle
  have him_neg : u.im * S.im < 0 := by nlinarith
  have hSim_ne : S.im ≠ 0 := right_ne_zero_of_mul him_neg.ne
  have huim_ne : u.im ≠ 0 := left_ne_zero_of_mul him_neg.ne
  have hY_neg : u.im * (u.re * u.im - d.re * d.im) < 0 := by
    have h1 : S.re * (u.im * S.im) < 0 := mul_neg_of_pos_of_neg hS_re him_neg
    have h2 : S.re * (u.im * S.im) = u.im * (u.re * u.im - d.re * d.im) := by
      calc
        S.re * (u.im * S.im) = u.im * (S.re * S.im) := by ring
        _ = u.im * (u.re * u.im - d.re * d.im) := by rw [hY]
    linarith
  have hdim_gt : |u.im| < |d.im| := by
    have h1 : u.im * d.re * d.im ≤ |u.im| * u.re * |d.im| := by
      calc
        u.im * d.re * d.im ≤ |u.im * d.re * d.im| := le_abs_self _
        _ = |u.im| * |d.re| * |d.im| := by rw [abs_mul, abs_mul]
        _ ≤ |u.im| * u.re * |d.im| := by gcongr
    have h2 : u.re * |u.im| ^ 2 < u.re * (|u.im| * |d.im|) := by
      rw [sq_abs]; nlinarith
    have h3 : |u.im| ^ 2 < |u.im| * |d.im| := lt_of_mul_lt_mul_left h2 hu_re.le
    nlinarith [abs_pos.mpr huim_ne]
  have hdim_sq : u.im ^ 2 < d.im ^ 2 := sq_lt_sq.mpr hdim_gt
  have hSre2_gt : |u.im| * |d.im| - u.im ^ 2 < S.re ^ 2 := by
    have hSim_pos : 0 < S.im ^ 2 := sq_pos_of_ne_zero hSim_ne
    have h1 : |u.im| * |d.im| ≤ d.im ^ 2 := by
      rw [← sq_abs d.im]; nlinarith [abs_nonneg u.im, abs_nonneg d.im]
    linarith
  have hprod_lt : |u.im| * |u.re * u.im - d.re * d.im| < u.re * S.re ^ 2 := by
    have h1 : |u.im| * |u.re * u.im - d.re * d.im| =
        -(u.im * (u.re * u.im - d.re * d.im)) := by
      rw [← abs_mul, abs_of_neg hY_neg]
    have h2 : u.im * d.re * d.im ≤ |u.im| * u.re * |d.im| := by
      calc
        u.im * d.re * d.im ≤ |u.im * d.re * d.im| := le_abs_self _
        _ = |u.im| * |d.re| * |d.im| := by rw [abs_mul, abs_mul]
        _ ≤ |u.im| * u.re * |d.im| := by gcongr
    have h3 : u.re * (|u.im| * |d.im| - u.im ^ 2) < u.re * S.re ^ 2 :=
      mul_lt_mul_of_pos_left hSre2_gt hu_re
    linarith
  have hsq_lt : u.im ^ 2 * (u.re * u.im - d.re * d.im) ^ 2 < u.re ^ 2 * (S.re ^ 2) ^ 2 := by
    have hnonneg : 0 ≤ |u.im| * |u.re * u.im - d.re * d.im| :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hsq := (sq_lt_sq₀ hnonneg (le_trans hnonneg hprod_lt.le)).mpr hprod_lt
    simpa [mul_pow, sq_abs] using hsq
  have hsq_ge : u.re ^ 2 * (S.re ^ 2) ^ 2 ≤ u.im ^ 2 * (u.re * u.im - d.re * d.im) ^ 2 := by
    have h1 : u.re * S.re ≤ -(u.im * S.im) := by linarith
    have h2 : (u.re * S.re) ^ 2 ≤ (-(u.im * S.im)) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_pos (mul_pos hu_re hS_re), abs_of_nonneg (by linarith)])
    have h3 : u.re ^ 2 * S.re ^ 2 ≤ u.im ^ 2 * S.im ^ 2 := by linarith
    have h4 : (u.re ^ 2 * S.re ^ 2) * S.re ^ 2 ≤ (u.im ^ 2 * S.im ^ 2) * S.re ^ 2 :=
      mul_le_mul_of_nonneg_right h3 (sq_nonneg S.re)
    have h5 :
        (u.im ^ 2 * S.im ^ 2) * S.re ^ 2 = u.im ^ 2 * (u.re * u.im - d.re * d.im) ^ 2 := by
      calc
        (u.im ^ 2 * S.im ^ 2) * S.re ^ 2 = u.im ^ 2 * (S.re * S.im) ^ 2 := by ring
        _ = u.im ^ 2 * (u.re * u.im - d.re * d.im) ^ 2 := by rw [hY]
    linarith
  linarith

lemma sqrt_add_sq_div_re_pos {B u : ℂ} (h : |B.im| < u.re) :
    0 < (Complex.sqrt (B ^ 2 + u ^ 2) / u).re := by
  have hu_re : 0 < u.re := lt_of_le_of_lt (abs_nonneg B.im) h
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hu_re; exact lt_irrefl 0 hu_re
  have hd : |(Complex.I * B).re| < u.re := by simpa [mul_re] using h
  have hpos := (re_mul_sqrt_sub_sq_pos hd).2
  have hquad : u ^ 2 - (Complex.I * B) ^ 2 = B ^ 2 + u ^ 2 := by
    rw [mul_pow, Complex.I_sq]; ring
  rw [hquad] at hpos
  rw [div_eq_mul_inv, Complex.inv_def, Complex.ofReal_inv, ← div_eq_mul_inv,
    ← mul_div_assoc, Complex.div_ofReal_re]
  refine div_pos ?_ (Complex.normSq_pos.mpr hu_ne)
  simp only [mul_re, conj_re, conj_im]
  linarith

lemma discreteJ_nat_eq_mul_discreteI (n t : ℕ) (c : ℂ) :
    discreteJ n c t = Complex.I ^ n * discreteI n (-Complex.I * c) t := by
  rw [discreteJ_of_nonneg n c (Int.natCast_nonneg t),
    discreteI_of_nonneg n (-Complex.I * c) (Int.natCast_nonneg t)]
  have harg : (-Complex.I * c) ^ 2 = -c ^ 2 := by
    calc
      (-Complex.I * c) ^ 2 = (-Complex.I) ^ 2 * c ^ 2 := by ring
      _ = -c ^ 2 := by simp
  have hpref : -(-Complex.I * c) / 2 = -Complex.I * (-c / 2) := by ring
  rw [harg, hpref, mul_pow]
  calc
    (-c / 2) ^ n * (ascPochhammer ℂ n).eval (-(t : ℂ)) / (n ! : ℂ) *
        ordinaryHypergeometric (((n : ℂ) - (t : ℂ)) / 2) (((n : ℂ) - (t : ℂ)) / 2 + 1 / 2)
          ((n : ℂ) + 1) (-c ^ 2) =
      (Complex.I * (-Complex.I)) ^ n *
        ((-c / 2) ^ n * (ascPochhammer ℂ n).eval (-(t : ℂ)) / (n ! : ℂ) *
          ordinaryHypergeometric (((n : ℂ) - (t : ℂ)) / 2) (((n : ℂ) - (t : ℂ)) / 2 + 1 / 2)
            ((n : ℂ) + 1) (-c ^ 2)) := by simp
    _ = Complex.I ^ n *
        ((-Complex.I) ^ n * (-c / 2) ^ n * (ascPochhammer ℂ n).eval (-(t : ℂ)) / (n ! : ℂ) *
          ordinaryHypergeometric (((n : ℂ) - (t : ℂ)) / 2) (((n : ℂ) - (t : ℂ)) / 2 + 1 / 2)
            ((n : ℂ) + 1) (-c ^ 2)) := by
      rw [mul_pow]; ring

lemma backDiscreteJ_eq_mul_backDiscreteI (n : ℕ) (c : ℂ) (t : ℤ) :
    backDiscreteJ n c t = Complex.I ^ n * backDiscreteI n (-Complex.I * c) t := by
  rw [backDiscreteJ_def, backDiscreteI_def]
  have harg : (-Complex.I * c) ^ 2 = -c ^ 2 := by
    calc
      (-Complex.I * c) ^ 2 = (-Complex.I) ^ 2 * c ^ 2 := by ring
      _ = -c ^ 2 := by simp
  have hpref : -Complex.I * c / 2 = -Complex.I * (c / 2) := by ring
  rw [harg, hpref, mul_pow]
  calc
    (c / 2) ^ n * (ascPochhammer ℂ n).eval (t : ℂ) / (n ! : ℂ) *
        hypergeomHalfShift n t (-c ^ 2) =
      (Complex.I * (-Complex.I)) ^ n *
        ((c / 2) ^ n * (ascPochhammer ℂ n).eval (t : ℂ) / (n ! : ℂ) *
          hypergeomHalfShift n t (-c ^ 2)) := by simp
    _ = Complex.I ^ n *
        ((-Complex.I) ^ n * (c / 2) ^ n * (ascPochhammer ℂ n).eval (t : ℂ) / (n ! : ℂ) *
          hypergeomHalfShift n t (-c ^ 2)) := by
      rw [mul_pow]; ring

lemma backDiscreteI_zero_eq_zero {n : ℕ} (hn : 1 ≤ n) (c : ℂ) :
    backDiscreteI n c 0 = 0 := by
  rw [backDiscreteI_def]
  have h0 : (ascPochhammer ℂ n).eval ((0 : ℤ) : ℂ) = 0 := by
    simpa using ascPochhammer_eval_neg_nat_of_lt (n := n) (t := 0) (by omega)
  rw [h0]
  simp

lemma backDiscreteJ_zero_eq_zero {n : ℕ} (hn : 1 ≤ n) (c : ℂ) :
    backDiscreteJ n c 0 = 0 := by
  rw [backDiscreteJ_eq_mul_backDiscreteI, backDiscreteI_zero_eq_zero hn, mul_zero]

lemma ordinaryHypergeometric_zero_left (b c z : ℂ) :
    ordinaryHypergeometric 0 b c z = 1 := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    have h0 : (ascPochhammer ℂ k).eval (0 : ℂ) = 0 := by
      simpa using ascPochhammer_eval_neg_nat_of_lt (n := k) (t := 0) (Nat.pos_of_ne_zero hk)
    simp [h0]

lemma backDiscreteI_zero_zero (c : ℂ) : backDiscreteI 0 c 0 = 1 := by
  rw [backDiscreteI_def, hypergeomHalfShift_def, quadraticHypergeom_def]
  simp [ordinaryHypergeometric_zero_left]

lemma analyticAt_complex_sqrt_comp {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hslit : f z ∈ slitPlane) :
    AnalyticAt ℂ (fun v ↦ Complex.sqrt (f v)) z := by
  have h := hf.cpow (analyticAt_const (v := (2⁻¹ : ℂ))) hslit
  simpa only [Complex.sqrt, one_div] using h

/-- Cauchy power-series continuation: if `g` is complex-analytic on `Metric.ball 0 R` and agrees
with `∑' t, a t * u ^ t` on a small subball `‖u‖ < r₀` (`0 < r₀`), then `HasSum` holds on the
entire open disk `‖w‖ < R`. -/
theorem hasSum_of_analyticOnNhd_ball {a : ℕ → ℂ} {g : ℂ → ℂ} {r₀ R : ℝ}
    (hr₀ : 0 < r₀) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 R))
    (hsmall : ∀ u : ℂ, ‖u‖ < r₀ → HasSum (fun t : ℕ ↦ a t * u ^ t) (g u))
    {w : ℂ} (hw : ‖w‖ < R) :
    HasSum (fun t : ℕ ↦ a t * w ^ t) (g w) := by
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg w) hw
  set R₁ : ℝ := (‖w‖ + R) / 2
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; linarith [norm_nonneg w]
  have hw_lt : ‖w‖ < R₁ := by dsimp [R₁]; linarith
  have hR₁_lt : R₁ < R := by dsimp [R₁]; linarith
  let R₁_nn : ℝ≥0 := ⟨R₁, hR₁_pos.le⟩
  have hR₁_nn_pos : (0 : ℝ≥0) < R₁_nn := Subtype.mk_lt_mk.mpr hR₁_pos
  have hsub : Metric.closedBall (0 : ℂ) R₁_nn ⊆ Metric.ball (0 : ℂ) R := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hu hR₁_lt
  have hp₁ : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 R₁_nn) 0 R₁_nn :=
    (hg.differentiableOn.mono hsub).hasFPowerSeriesOnBall hR₁_nn_pos
  set r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := half_pos hr₀
  have hr₁_lt : r₁ < r₀ := half_lt_self hr₀
  let r₁_nn : ℝ≥0 := ⟨r₁, hr₁_pos.le⟩
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hsum_r₁ : Summable (fun t : ℕ ↦ ‖p t‖ * (r₁_nn : ℝ) ^ t) := by
    have hs := (hsmall (r₁ : ℂ) (by
      rw [Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le]; exact hr₁_lt)).summable.norm
    refine hs.congr fun t ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr₁_pos.le]
    rfl
  have hrad_ge : (r₁_nn : ℝ≥0∞) ≤ p.radius := p.le_radius_of_summable hsum_r₁
  have hrad_pos : 0 < p.radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.mpr (Subtype.mk_lt_mk.mpr hr₁_pos)) hrad_ge
  have hp₀ : HasFPowerSeriesAt p.sum p 0 := (p.hasFPowerSeriesOnBall hrad_pos).hasFPowerSeriesAt
  have hev : p.sum =ᶠ[𝓝 (0 : ℂ)] g := by
    have hball_mem : Metric.ball (0 : ℂ) r₁ ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hr₁_pos
    filter_upwards [hball_mem] with u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hu_eball : u ∈ Metric.eball (0 : ℂ) p.radius := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      have h1 : ENNReal.ofReal ‖u‖ < (r₁_nn : ℝ≥0∞) :=
        (ENNReal.ofReal_lt_coe_iff (norm_nonneg u)).mpr hu
      exact lt_of_lt_of_le h1 hrad_ge
    have hp_sum := (p.hasFPowerSeriesOnBall hrad_pos).hasSum_sub hu_eball
    simp only [sub_zero, p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hp_sum
    exact hp_sum.unique (hsmall u (lt_trans hu hr₁_lt))
  have hp_eq : p = cauchyPowerSeries g 0 R₁_nn :=
    hp₀.eq_formalMultilinearSeries_of_eventually hp₁.hasFPowerSeriesAt hev
  have hw_eball : w ∈ Metric.eball (0 : ℂ) R₁_nn := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_coe_iff (norm_nonneg w)).mpr hw_lt
  have hres := hp₁.hasSum_sub hw_eball
  rw [← hp_eq] at hres
  simpa only [sub_zero, p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hres

private lemma mul_mem_slitPlane_of_re_pos {z₁ z₂ : ℂ} (h₁ : 0 < z₁.re) (h₂ : 0 < z₂.re) :
    z₁ * z₂ ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases him : (z₁ * z₂).im = 0
  · left
    simp only [mul_im] at him
    simp only [mul_re]
    have hy : z₁.re * (z₁.re * z₂.re - z₁.im * z₂.im) =
        z₂.re * (z₁.re ^ 2 + z₁.im ^ 2) - z₁.im * (z₁.re * z₂.im + z₁.im * z₂.re) := by ring
    rw [him, mul_zero, sub_zero] at hy
    have hpos : 0 < z₂.re * (z₁.re ^ 2 + z₁.im ^ 2) :=
      mul_pos h₂ (add_pos_of_pos_of_nonneg (sq_pos_of_pos h₁) (sq_nonneg _))
    nlinarith
  · exact Or.inr him

lemma one_le_max_norm_one_sub_add (d : ℂ) :
    1 ≤ max ‖1 - d‖ ‖1 + d‖ := by
  have h2 : (2 : ℝ) = ‖(1 - d) + (1 + d)‖ := by norm_num
  have hle : ‖(1 - d) + (1 + d)‖ ≤ ‖1 - d‖ + ‖1 + d‖ := norm_add_le _ _
  linarith [le_max_left ‖1 - d‖ ‖1 + d‖, le_max_right ‖1 - d‖ ‖1 + d‖]

lemma max_norm_one_sub_add_le (d : ℂ) :
    max ‖1 - d‖ ‖1 + d‖ ≤ 1 + ‖d‖ := by
  refine max_le ?_ ?_
  · simpa using norm_sub_le (1 : ℂ) d
  · simpa using norm_add_le (1 : ℂ) d

lemma fwdDisk_slitPlane {d w : ℂ} (hw : ‖w‖ < 1 / max ‖1 - d‖ ‖1 + d‖) :
    (1 - w) ^ 2 - d ^ 2 * w ^ 2 ∈ slitPlane := by
  have hmax_pos : 0 < max ‖1 - d‖ ‖1 + d‖ :=
    lt_of_lt_of_le zero_lt_one (one_le_max_norm_one_sub_add d)
  have hmul_lt : ‖w‖ * max ‖1 - d‖ ‖1 + d‖ < 1 := (lt_div_iff₀ hmax_pos).mp hw
  have h1 : ‖(1 - d) * w‖ < 1 := by
    rw [norm_mul, mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg w)) hmul_lt
  have h2 : ‖(1 + d) * w‖ < 1 := by
    rw [norm_mul, mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg w)) hmul_lt
  have hfac : (1 - w) ^ 2 - d ^ 2 * w ^ 2 = (1 - (1 - d) * w) * (1 - (1 + d) * w) := by ring
  rw [hfac]
  exact mul_mem_slitPlane_of_re_pos
    (Complex.re_one_sub_pos_of_norm_lt_one h1) (Complex.re_one_sub_pos_of_norm_lt_one h2)

lemma backDisk_slitPlane {c w : ℂ} (hc : |c.im| < 1)
    (hw : ‖w‖ < min ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖) :
    (w - 1) ^ 2 + c ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hre_le, him_eq⟩
  set α : ℝ := -w.im
  set β : ℝ := w.re - 1
  have hw_re : w.re = 1 + β := by dsimp [β]; ring
  have hw_im : w.im = -α := by dsimp [α]; ring
  have hw_sq : ‖w‖ ^ 2 = (1 + β) ^ 2 + α ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw_re, hw_im]; ring
  have hR_sq : min ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖ ^ 2 =
      (1 - |c.im|) ^ 2 + c.re ^ 2 := by
    have h1 : ‖1 - Complex.I * c‖ ^ 2 = (1 + c.im) ^ 2 + c.re ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sub_re, sub_im, mul_re, mul_im]; ring
    have h2 : ‖1 + Complex.I * c‖ ^ 2 = (1 - c.im) ^ 2 + c.re ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [add_re, add_im, mul_re, mul_im]; ring
    rcases le_or_gt 0 c.im with hcim | hcim
    · have hle : ‖1 + Complex.I * c‖ ≤ ‖1 - Complex.I * c‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), h1, h2]; nlinarith
      rw [min_eq_right hle, h2, abs_of_nonneg hcim]
    · have hle : ‖1 - Complex.I * c‖ ≤ ‖1 + Complex.I * c‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), h1, h2]; nlinarith
      rw [min_eq_left hle, h1, abs_of_neg hcim]; ring
  have him_prod : α * β = c.re * c.im := by
    simp only [add_im, sq, mul_im, sub_re, sub_im, one_re, one_im] at him_eq
    dsimp [α, β]; linarith
  have hre_ineq : c.re ^ 2 - c.im ^ 2 ≤ α ^ 2 - β ^ 2 := by
    simp only [add_re, sq, mul_re, sub_re, sub_im, one_re, one_im] at hre_le
    dsimp [α, β]; linarith
  have hβ_sq : β ^ 2 ≤ c.im ^ 2 := by
    by_cases hβ0 : β = 0
    · rw [hβ0, zero_pow two_ne_zero]; exact sq_nonneg c.im
    · have hpos : 0 < c.re ^ 2 + β ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hβ0)
      have hfac : 0 ≤ (c.im ^ 2 - β ^ 2) * (c.re ^ 2 + β ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_right hre_ineq (sq_nonneg β)
        have hab : α ^ 2 * β ^ 2 = c.re ^ 2 * c.im ^ 2 := by
          calc α ^ 2 * β ^ 2 = (α * β) ^ 2 := by ring
            _ = (c.re * c.im) ^ 2 := by rw [him_prod]
            _ = c.re ^ 2 * c.im ^ 2 := by ring
        nlinarith
      nlinarith
  have hα_ge : 0 ≤ α ^ 2 - c.re ^ 2 := by
    by_cases hβ0 : β = 0
    · rw [hβ0, mul_zero] at him_prod
      rcases mul_eq_zero.mp him_prod.symm with hcre0 | hcim0
      · rw [hcre0, zero_pow two_ne_zero, sub_zero]; exact sq_nonneg α
      · rw [hβ0, hcim0] at hre_ineq; linarith
    · have hβ2_pos : 0 < β ^ 2 := sq_pos_of_ne_zero hβ0
      have hprod_ge : 0 ≤ β ^ 2 * (α ^ 2 - c.re ^ 2) := by
        have hab : β ^ 2 * α ^ 2 = c.re ^ 2 * c.im ^ 2 := by
          calc β ^ 2 * α ^ 2 = (α * β) ^ 2 := by ring
            _ = (c.re * c.im) ^ 2 := by rw [him_prod]
            _ = c.re ^ 2 * c.im ^ 2 := by ring
        nlinarith
      nlinarith
  have habs_β : |β| ≤ |c.im| := sq_le_sq.mp hβ_sq
  have h1 : 0 ≤ β + |c.im| := by linarith [neg_abs_le β]
  have h2 : 0 ≤ 2 + β - |c.im| := by linarith [neg_abs_le β]
  have hprod_nonneg : 0 ≤ (β + |c.im|) * (2 + β - |c.im|) := mul_nonneg h1 h2
  have hw_lt_sq : ‖w‖ ^ 2 < min ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖ ^ 2 :=
    sq_lt_sq₀ (norm_nonneg w) (le_trans (norm_nonneg w) hw.le) |>.mpr hw
  rw [hw_sq, hR_sq] at hw_lt_sq
  have hdiff : ((1 + β) ^ 2 + α ^ 2) - ((1 - |c.im|) ^ 2 + c.re ^ 2) =
      (α ^ 2 - c.re ^ 2) + (β + |c.im|) * (2 + β - |c.im|) := by ring
  linarith

lemma sub_im_le_min_norm (c : ℂ) :
    1 - |c.im| ≤ min ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖ := by
  refine le_min ?_ ?_
  · have hre : 1 - |c.im| ≤ (1 - Complex.I * c).re := by
      simp only [sub_re, one_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, sub_neg_eq_add]
      linarith [neg_abs_le c.im]
    exact le_trans hre (Complex.re_le_norm _)
  · have hre : 1 - |c.im| ≤ (1 + Complex.I * c).re := by
      simp only [add_re, one_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]
      linarith [le_abs_self c.im]
    exact le_trans hre (Complex.re_le_norm _)

lemma norm_backDiscreteJ_le_of_abs_im_lt_one (n : ℕ) {c : ℂ} (hc : |c.im| < 1) (t : ℕ) :
    ‖backDiscreteJ n c t‖ ≤ (1 - |c.im|) ^ (-(t : ℤ)) := by
  set δ : ℝ := 1 - |c.im|
  have hδ_pos : 0 < δ := sub_pos.mpr hc
  rw [backDiscreteJ_eq_integral_of_abs_im_lt_one n hc t, norm_mul, norm_div, norm_pow,
    norm_neg, norm_I, one_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hint_le : ‖∫ ψ in (0 : ℝ)..Real.pi,
      (Real.cos ((n : ℝ) * ψ) : ℂ) *
        (1 - Complex.I * c * (Real.cos ψ : ℂ)) ^ (-(t : ℤ))‖ ≤
      δ ^ (-(t : ℤ)) * |Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ψ _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_zpow]
    have hre : δ ≤ (1 - Complex.I * c * (Real.cos ψ : ℂ)).re := by
      have hre_eq : (1 - Complex.I * c * (Real.cos ψ : ℂ)).re = 1 + c.im * Real.cos ψ := by
        simp [sub_re, mul_re, Complex.cos_ofReal_re]
      rw [hre_eq]
      have habs : |c.im * Real.cos ψ| ≤ |c.im| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one ψ)
      dsimp [δ]; linarith [(abs_le.mp habs).1]
    have hnorm_ge : δ ≤ ‖1 - Complex.I * c * (Real.cos ψ : ℂ)‖ :=
      le_trans hre (Complex.re_le_norm _)
    have hzpow_le : ‖1 - Complex.I * c * (Real.cos ψ : ℂ)‖ ^ (-(t : ℤ)) ≤ δ ^ (-(t : ℤ)) := by
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
      exact inv_anti₀ (pow_pos hδ_pos t) (pow_le_pow_left₀ hδ_pos.le hnorm_ge t)
    calc |Real.cos ((n : ℝ) * ψ)| * ‖1 - Complex.I * c * (Real.cos ψ : ℂ)‖ ^ (-(t : ℤ))
        ≤ 1 * δ ^ (-(t : ℤ)) :=
          mul_le_mul (Real.abs_cos_le_one _) hzpow_le (zpow_nonneg (norm_nonneg _) _) zero_le_one
      _ = δ ^ (-(t : ℤ)) := one_mul _
  rw [sub_zero, abs_of_pos Real.pi_pos] at hint_le
  calc (1 / Real.pi) * ‖∫ ψ in (0 : ℝ)..Real.pi,
        (Real.cos ((n : ℝ) * ψ) : ℂ) *
          (1 - Complex.I * c * (Real.cos ψ : ℂ)) ^ (-(t : ℤ))‖
      ≤ (1 / Real.pi) * (δ ^ (-(t : ℤ)) * Real.pi) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = δ ^ (-(t : ℤ)) := by field_simp [Real.pi_ne_zero]

end DoubleBinomialAndBranch

end Papers.arxiv_2306_14656
