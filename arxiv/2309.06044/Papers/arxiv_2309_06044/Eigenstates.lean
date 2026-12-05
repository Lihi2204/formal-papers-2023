module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiğit Can Acar, Lorena Acevedo, Şengül
   Kuru, "Unusual isospectral factorizations of shape invariant Hamiltonians with Scarf II
   potential", arXiv:2309.06044, https://arxiv.org/abs/2309.06044v2, DOI:
   https://doi.org/10.1088/1402-4896/ad081c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06044.GroundStates

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Scarf II Real Shift Operator Actions on Jacobi Excited States

Formalization of the Jacobi-polynomial derivative and parameter-shift identities, the ground-times-
polynomial differentiation formula, and the universal real Darboux raising and lowering actions
$A_{\alpha,\beta+2}^+ \psi_{\alpha,\beta}^n = 4(n + 1)\,\psi_{\alpha,\beta+2}^{n+1}$ and
$A_{\alpha,\beta}^- \psi_{\alpha,\beta}^{n+1} = (\beta - 2 - n)\,\psi_{\alpha,\beta-2}^n$ from
Section 2.1 of Acar, Acevedo, and Kuru (`arXiv:2309.06044v2`).

## Main declarations

* **Jacobi & exponential identities**: `cexp_I_mul_arctan_sinh`, `hasDerivAt_ground_mul_poly`,
  `val_scarfEigenfun_eq_ground_mul_poly`, `deriv_scarfEigenfun_val`.
* **Real shift operator actions**: `realShiftMinus_scarfEigenfun_zero`,
  `realShiftMinus_scarfEigenfun_succ`, `realShiftPlus_scarfEigenfun`.

## Source correspondence

- `scarf2_arxiv_23v2.tex`, `\label{apmpsin}`–`\label{psin}`
  (lines 139–156): real shift operator lowering and raising actions on $\psi_{\alpha,\beta}^n$
  (`realShiftMinus_scarfEigenfun_zero`, `realShiftMinus_scarfEigenfun_succ`,
  `realShiftPlus_scarfEigenfun`).

## Formalization Notes

None (see `LeftHierarchy.lean` for `\label{psin}` and `\label{e1}` errata).
-/

public section

open Finset Polynomial
open scoped ContDiff

namespace Papers.arxiv_2309_06044

private lemma hasDerivAt_scarfGroundState (α β N₀ : ℂ) (x : ℝ) :
    HasDerivAt (scarfGroundState α β N₀).val
      (-(α / Real.cosh (2 * x) + (β - 1) * Real.tanh (2 * x)) *
        (scarfGroundState α β N₀).val x) x := by
  have hfn : (scarfGroundState α β N₀).val =
      fun y : ℝ ↦ N₀ * Complex.exp (-(α / 2) * (Real.gudermannian (2 * y) : ℂ)) *
        Complex.exp (((-β + 1) / 2) * (Real.log (Real.cosh (2 * y)) : ℂ)) :=
    funext (val_scarfGroundState_eq_gudermannian α β N₀)
  rw [hfn]
  have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have hgd_r : HasDerivAt (fun y : ℝ ↦ Real.gudermannian (2 * y)) ((Real.cosh (2 * x))⁻¹ * 2) x :=
    (Real.hasDerivAt_gudermannian (2 * x)).comp x h2
  have hgd_c : HasDerivAt (fun y : ℝ ↦ -(α / 2) * (Real.gudermannian (2 * y) : ℂ))
      (-(α / (Real.cosh (2 * x) : ℂ))) x := by
    refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hgd_r).const_mul
      (-(α / 2))).congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_ofNat, div_eq_mul_inv]
    ring
  have hlog_r : HasDerivAt (fun y : ℝ ↦ Real.log (Real.cosh (2 * y)))
      (2 * Real.tanh (2 * x)) x := by
    refine (h2.cosh.log (Real.cosh_pos (2 * x)).ne').congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]; ring
  have hlog_c : HasDerivAt (fun y : ℝ ↦ ((-β + 1) / 2) * (Real.log (Real.cosh (2 * y)) : ℂ))
      (-(β - 1) * (Real.tanh (2 * x) : ℂ)) x := by
    refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hlog_r).const_mul
      ((-β + 1) / 2)).congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  refine ((hgd_c.cexp.const_mul N₀).mul hlog_c.cexp).congr_deriv ?_
  ring

private lemma deriv_jacobiPoly_eq (K : Type*) [Field K] [CharZero K] (μ ν : K) (n : ℕ) :
    (Polynomial.jacobiPoly K μ ν (n + 1)).derivative =
      C (((n : K) + 2 + μ + ν) / 2) * Polynomial.jacobiPoly K (μ + 1) (ν + 1) n := by
  rw [Polynomial.jacobiPoly_eq_sum_sub_one, Polynomial.jacobiPoly_eq_sum_sub_one,
    derivative_sum, sum_range_succ', derivative_C_mul, pow_zero, derivative_one, mul_zero,
    add_zero, mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd : ((C (2 : K)⁻¹ * (X - 1)) ^ (j + 1)).derivative =
      C (((j : K) + 1) * 2⁻¹) * (C (2 : K)⁻¹ * (X - 1)) ^ j := by
    have hdx : (C (2 : K)⁻¹ * (X - 1)).derivative = C (2 : K)⁻¹ := by simp
    rw [derivative_pow, Nat.add_sub_cancel, hdx, Nat.cast_add, Nat.cast_one]
    simp only [map_mul]; ring
  rw [derivative_C_mul, hd]
  have h1 : Ring.choose (μ + ((n + 1 : ℕ) : K)) (n + 1 - (j + 1)) =
      Ring.choose (μ + 1 + (n : K)) (n - j) := by
    rw [Nat.add_sub_add_right]; congr 1; push_cast; ring
  have hsm := Ring.choose_smul_choose ((n : K) + 2 + μ + ν + (j : K)) (show j ≤ j + 1 by omega)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
    Ring.choose_one_right] at hsm
  have h2 :
      ((j : K) + 1) * Ring.choose (((n + 1 : ℕ) : K) + μ + ν + ((j + 1 : ℕ) : K)) (j + 1) =
        ((n : K) + 2 + μ + ν) * Ring.choose ((n : K) + (μ + 1) + (ν + 1) + (j : K)) j := by
    have hsm' : ((j : K) + 1) * Ring.choose ((n : K) + 2 + μ + ν + (j : K)) (j + 1) =
        Ring.choose ((n : K) + 2 + μ + ν + (j : K)) j * ((n : K) + 2 + μ + ν) := by
      have hcast : ((j + 1 : ℕ) : K) = (j : K) + 1 := by push_cast; ring
      have hsub : (n : K) + 2 + μ + ν + (j : K) - (j : K) = (n : K) + 2 + μ + ν := by ring
      rw [hcast, hsub] at hsm
      exact hsm
    have ha1 :
        ((n + 1 : ℕ) : K) + μ + ν + ((j + 1 : ℕ) : K) = (n : K) + 2 + μ + ν + (j : K) := by
      push_cast; ring
    have ha2 : (n : K) + (μ + 1) + (ν + 1) + (j : K) = (n : K) + 2 + μ + ν + (j : K) := by ring
    rw [ha1, ha2, hsm', mul_comm]
  rw [h1]
  have hcoef : Ring.choose (μ + 1 + (n : K)) (n - j) *
        Ring.choose (((n + 1 : ℕ) : K) + μ + ν + ((j + 1 : ℕ) : K)) (j + 1) *
          (((j : K) + 1) * 2⁻¹) =
      ((n : K) + 2 + μ + ν) / 2 *
        (Ring.choose (μ + 1 + (n : K)) (n - j) *
          Ring.choose ((n : K) + (μ + 1) + (ν + 1) + (j : K)) j) := by
    rw [div_eq_mul_inv]
    linear_combination 2⁻¹ * Ring.choose (μ + 1 + (n : K)) (n - j) * h2
  calc C (Ring.choose (μ + 1 + (n : K)) (n - j) *
          Ring.choose (((n + 1 : ℕ) : K) + μ + ν + ((j + 1 : ℕ) : K)) (j + 1)) *
        (C (((j : K) + 1) * 2⁻¹) * (C (2 : K)⁻¹ * (X - 1)) ^ j)
      = C (Ring.choose (μ + 1 + (n : K)) (n - j) *
          Ring.choose (((n + 1 : ℕ) : K) + μ + ν + ((j + 1 : ℕ) : K)) (j + 1) *
          (((j : K) + 1) * 2⁻¹)) * (C (2 : K)⁻¹ * (X - 1)) ^ j := by
        simp only [map_mul]; ring
    _ = C (((n : K) + 2 + μ + ν) / 2 *
          (Ring.choose (μ + 1 + (n : K)) (n - j) *
            Ring.choose ((n : K) + (μ + 1) + (ν + 1) + (j : K)) j)) *
          (C (2 : K)⁻¹ * (X - 1)) ^ j := by rw [hcoef]
    _ = _ := by simp only [map_mul]; ring

private lemma jacobiPoly_shift_up_aux (K : Type*) [Field K] [CharZero K] (μ ν : K) (n : ℕ) :
    (1 - X ^ 2) * (Polynomial.jacobiPoly K μ ν n).derivative +
      (C (ν - μ) - C (μ + ν) * X) * Polynomial.jacobiPoly K μ ν n =
      -C (2 * ((n : K) + 1)) * Polynomial.jacobiPoly K (μ - 1) (ν - 1) (n + 1) := by
  let A : K[X] := C (2 : K)⁻¹ * (X - 1)
  let B : K[X] := C (2 : K)⁻¹ * (X + 1)
  have h2i : (C (2 : K) * C (2 : K)⁻¹ : K[X]) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have h4i : (C (4 : K) * C (2 : K)⁻¹ * C (2 : K)⁻¹ : K[X]) = 1 := by
    rw [← map_mul, ← map_mul, show (4 : K) * 2⁻¹ * 2⁻¹ = 1 by norm_num, map_one]
  have h1X2 : (1 - X ^ 2 : K[X]) = -C 4 * A * B := by
    have hAB : C 4 * A * B = X ^ 2 - 1 := by
      rw [show C 4 * A * B = (C (4 : K) * C (2 : K)⁻¹ * C (2 : K)⁻¹) * (X ^ 2 - 1) by
        simp only [A, B]; ring, h4i, one_mul]
    calc (1 - X ^ 2 : K[X]) = -(X ^ 2 - 1) := by ring
      _ = -(C 4 * A * B) := by rw [hAB]
      _ = -C 4 * A * B := by ring
  have hlin : C (ν - μ) - C (μ + ν) * X = -C (2 * μ) * B - C (2 * ν) * A := by
    have hA2 : C 2 * A = X - 1 := by
      rw [show C (2 : K) * A = (C (2 : K) * C (2 : K)⁻¹) * (X - 1) by simp only [A]; ring, h2i,
        one_mul]
    have hB2 : C 2 * B = X + 1 := by
      rw [show C (2 : K) * B = (C (2 : K) * C (2 : K)⁻¹) * (X + 1) by simp only [B]; ring, h2i,
        one_mul]
    calc C (ν - μ) - C (μ + ν) * X
        = -C μ * (X + 1) - C ν * (X - 1) := by simp only [map_sub, map_add]; ring
      _ = -C μ * (C 2 * B) - C ν * (C 2 * A) := by rw [← hA2, ← hB2]
      _ = _ := by simp only [map_mul, map_ofNat]; ring
  have hAd : A.derivative = C (2 : K)⁻¹ := by simp [A]
  have hBd : B.derivative = C (2 : K)⁻¹ := by simp [B]
  let c : ℕ → K := fun k ↦ Ring.choose (μ + n) k * Ring.choose (ν + n) (n - k)
  let c' : ℕ → K := fun k ↦ Ring.choose (μ - 1 + (n + 1 : ℕ)) k *
    Ring.choose (ν - 1 + (n + 1 : ℕ)) (n + 1 - k)
  have hc'_eq : ∀ k, c' k = Ring.choose (μ + n) k * Ring.choose (ν + n) (n + 1 - k) := fun k ↦ by
    dsimp [c']; push_cast; ring_nf
  have hP : Polynomial.jacobiPoly K μ ν n =
      ∑ k ∈ range (n + 1), C (c k) * (A ^ (n - k) * B ^ k) := by
    rw [Polynomial.jacobiPoly_def]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hP' : Polynomial.jacobiPoly K (μ - 1) (ν - 1) (n + 1) =
      ∑ k ∈ range (n + 2), C (c' k) * (A ^ (n + 1 - k) * B ^ k) := by
    rw [Polynomial.jacobiPoly_def]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hmon : ∀ k ≤ n, (1 - X ^ 2) * (A ^ (n - k) * B ^ k).derivative +
      (C (ν - μ) - C (μ + ν) * X) * (A ^ (n - k) * B ^ k) =
      -C (2 * ((n - k : K) + μ)) * (A ^ (n - k) * B ^ (k + 1)) -
        C (2 * ((k : K) + ν)) * (A ^ (n - k + 1) * B ^ k) := fun k hk ↦ by
    rw [derivative_mul, derivative_pow, derivative_pow, hAd, hBd, h1X2, hlin]
    have hA_c : A * (C ((n - k : ℕ) : K) * A ^ (n - k - 1) * C (2 : K)⁻¹) =
        C (((n - k : ℕ) : K) * 2⁻¹) * A ^ (n - k) := by
      cases hnk : n - k with
      | zero => simp
      | succ r => rw [Nat.add_sub_cancel, pow_succ']; simp only [map_mul]; ring
    have hB_c : B * (C (k : K) * B ^ (k - 1) * C (2 : K)⁻¹) = C ((k : K) * 2⁻¹) * B ^ k := by
      cases k with
      | zero => simp
      | succ r => rw [Nat.add_sub_cancel, pow_succ']; simp only [map_mul]; ring
    have hC42 : C (4 : K) * C (((n - k : ℕ) : K) * 2⁻¹) = C (2 * ((n - k : ℕ) : K)) := by
      rw [← map_mul]; congr 1; ring
    have hC42' : C (4 : K) * C ((k : K) * 2⁻¹) = C (2 * (k : K)) := by
      rw [← map_mul]; congr 1; ring
    calc (-C 4 * A * B) * (C ((n - k : ℕ) : K) * A ^ (n - k - 1) * C (2 : K)⁻¹ * B ^ k +
            A ^ (n - k) * (C (k : K) * B ^ (k - 1) * C (2 : K)⁻¹)) +
          (-C (2 * μ) * B - C (2 * ν) * A) * (A ^ (n - k) * B ^ k)
        = -C 4 * (A * (C ((n - k : ℕ) : K) * A ^ (n - k - 1) * C (2 : K)⁻¹)) * (B * B ^ k) -
          C 4 * (B * (C (k : K) * B ^ (k - 1) * C (2 : K)⁻¹)) * (A * A ^ (n - k)) -
          C (2 * μ) * (A ^ (n - k) * (B * B ^ k)) -
          C (2 * ν) * ((A * A ^ (n - k)) * B ^ k) := by ring
      _ = -(C 4 * C (((n - k : ℕ) : K) * 2⁻¹)) * (A ^ (n - k) * B ^ (k + 1)) -
          (C 4 * C ((k : K) * 2⁻¹)) * (A ^ (n - k + 1) * B ^ k) -
          C (2 * μ) * (A ^ (n - k) * B ^ (k + 1)) -
          C (2 * ν) * (A ^ (n - k + 1) * B ^ k) := by
          rw [hA_c, hB_c, ← pow_succ' B k, ← pow_succ' A (n - k)]; ring
      _ = _ := by
          rw [hC42, hC42', Nat.cast_sub hk]; simp only [map_mul, map_add]; ring
  rw [hP, hP', derivative_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  have hLHS : ∑ k ∈ range (n + 1),
      ((1 - X ^ 2) * (C (c k) * (A ^ (n - k) * B ^ k)).derivative +
        (C (ν - μ) - C (μ + ν) * X) * (C (c k) * (A ^ (n - k) * B ^ k))) =
      ∑ k ∈ range (n + 1), -C (c k * (2 * ((n - k : K) + μ))) * (A ^ (n - k) * B ^ (k + 1)) +
      ∑ k ∈ range (n + 1), -C (c k * (2 * ((k : K) + ν))) * (A ^ (n - k + 1) * B ^ k) := by
    rw [← sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [derivative_C_mul]
    have hm := congrArg (C (c k) * ·) (hmon k hkn)
    simp only [map_mul] at hm ⊢
    linear_combination hm
  have hS1 :
      ∑ k ∈ range (n + 1),
        -C (c k * (2 * ((n - k : K) + μ))) * (A ^ (n - k) * B ^ (k + 1)) =
      ∑ j ∈ range (n + 2),
        if 0 < j then
          -C (c (j - 1) * (2 * ((n - ((j - 1 : ℕ) : K) + μ)))) * (A ^ (n + 1 - j) * B ^ j)
        else 0 := by
    rw [sum_range_succ' _ (n + 1)]
    simp only [lt_irrefl, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, show n + 1 - (k + 1) = n - k by omega]
  have hS2 :
      ∑ k ∈ range (n + 1), -C (c k * (2 * ((k : K) + ν))) * (A ^ (n - k + 1) * B ^ k) =
      ∑ j ∈ range (n + 2),
        if j ≤ n then -C (c j * (2 * ((j : K) + ν))) * (A ^ (n + 1 - j) * B ^ j) else 0 := by
    rw [sum_range_succ _ (n + 1)]
    simp only [Nat.not_succ_le_self, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [hjn, ↓reduceIte, show n - j + 1 = n + 1 - j by omega]
  rw [hLHS, hS1, hS2, ← sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hcoef : (if 0 < j then c (j - 1) * (2 * ((n - ((j - 1 : ℕ) : K) + μ))) else 0) +
      (if j ≤ n then c j * (2 * ((j : K) + ν)) else 0) =
      2 * ((n : K) + 1) * c' j := by
    rw [hc'_eq]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [lt_irrefl, ↓reduceIte, Nat.zero_le, zero_add, Nat.cast_zero]
      have hsm_ν := Ring.choose_smul_choose (ν + (n : K)) (show n ≤ n + 1 by omega)
      rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
        Ring.choose_one_right] at hsm_ν
      have hν' : ((n : K) + 1) * Ring.choose (ν + (n : K)) (n + 1) =
          Ring.choose (ν + (n : K)) n * ν := by
        simpa [add_sub_cancel_right] using hsm_ν
      dsimp [c]; simp only [Ring.choose_zero_right, one_mul]
      linear_combination -2 * hν'
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      rcases eq_or_lt_of_le hj1 with rfl | hjlt
      · simp only [hjpos, ↓reduceIte, Nat.not_succ_le_self, add_zero, Nat.add_sub_cancel,
          Nat.sub_self, Ring.choose_zero_right, mul_one]
        have hsm_μ := Ring.choose_smul_choose (μ + (n : K)) (show n ≤ n + 1 by omega)
        rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
          Ring.choose_one_right] at hsm_μ
        have hμ' : ((n : K) + 1) * Ring.choose (μ + (n : K)) (n + 1) =
            Ring.choose (μ + (n : K)) n * μ := by
          simpa [add_sub_cancel_right] using hsm_μ
        dsimp [c]; simp only [Nat.sub_self, Ring.choose_zero_right, mul_one]
        linear_combination -2 * hμ'
      · have hjn : j ≤ n := Nat.lt_succ_iff.mp hjlt
        simp only [hjpos, ↓reduceIte, hjn]
        have hsm_μ := Ring.choose_smul_choose (μ + (n : K)) (show j - 1 ≤ j by omega)
        have hsub_j : j - (j - 1) = 1 := by omega
        have hch_j : j.choose (j - 1) = j := by
          rw [← Nat.choose_symm (by omega), hsub_j, Nat.choose_one_right]
        rw [hsub_j, hch_j, nsmul_eq_mul, Ring.choose_one_right] at hsm_μ
        have hμ' : (j : K) * Ring.choose (μ + (n : K)) j =
            Ring.choose (μ + (n : K)) (j - 1) * (μ + (n : K) - ((j - 1 : ℕ) : K)) := hsm_μ
        have hsm_ν := Ring.choose_smul_choose (ν + (n : K)) (show n - j ≤ n + 1 - j by omega)
        have hsub1 : n + 1 - j - (n - j) = 1 := by omega
        have hch1 : (n + 1 - j).choose (n - j) = n + 1 - j := by
          rw [← Nat.choose_symm (by omega), hsub1, Nat.choose_one_right]
        rw [hsub1, hch1, nsmul_eq_mul, Ring.choose_one_right] at hsm_ν
        have hν' : ((n + 1 - j : ℕ) : K) * Ring.choose (ν + (n : K)) (n + 1 - j) =
            Ring.choose (ν + (n : K)) (n - j) * (ν + (j : K)) := by
          have hcast : ν + (n : K) - ((n - j : ℕ) : K) = ν + (j : K) := by
            rw [Nat.cast_sub hjn]; ring
          simpa [hcast] using hsm_ν
        dsimp [c]
        have hnj_eq : n - (j - 1) = n + 1 - j := by omega
        rw [hnj_eq]
        rw [Nat.cast_sub hj1] at hν'
        have hjn1 : j - 1 ≤ n := by omega
        have hj1' : ((j - 1 : ℕ) : K) = (j : K) - 1 := by
          rw [Nat.cast_sub hjpos, Nat.cast_one]
        rw [hj1'] at hμ' ⊢
        push_cast at hμ' hν'
        linear_combination -2 * Ring.choose (ν + (n : K)) (n + 1 - j) * hμ' -
          2 * Ring.choose (μ + (n : K)) j * hν'
  rcases eq_or_ne j 0 with rfl | hj0
  · have hcoef0 : c 0 * (2 * (0 + ν)) = 2 * ((n : K) + 1) * c' 0 := by
      simpa [Nat.zero_le] using hcoef
    simp only [lt_irrefl, ↓reduceIte, Nat.zero_le, Nat.cast_zero]
    rw [zero_add, hcoef0, map_mul]; ring
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
    rcases eq_or_lt_of_le hj1 with rfl | hjlt
    · have hcoef1 : c n * (2 * ((n - (n : K) + μ))) = 2 * ((n : K) + 1) * c' (n + 1) := by
        simpa [hjpos] using hcoef
      simp only [hjpos, ↓reduceIte, Nat.not_succ_le_self, add_zero, Nat.add_sub_cancel]
      rw [hcoef1, map_mul]; ring
    · have hjn : j ≤ n := Nat.lt_succ_iff.mp hjlt
      have hcoefj :
          c (j - 1) * (2 * ((n - ((j - 1 : ℕ) : K) + μ))) + c j * (2 * ((j : K) + ν)) =
            2 * ((n : K) + 1) * c' j := by
        simpa [hjpos, hjn] using hcoef
      simp only [hjpos, ↓reduceIte, hjn]
      calc -C (c (j - 1) * (2 * ((n - ((j - 1 : ℕ) : K) + μ)))) * (A ^ (n + 1 - j) * B ^ j) +
            -C (c j * (2 * ((j : K) + ν))) * (A ^ (n + 1 - j) * B ^ j)
          = -C (c (j - 1) * (2 * ((n - ((j - 1 : ℕ) : K) + μ))) + c j * (2 * ((j : K) + ν))) *
              (A ^ (n + 1 - j) * B ^ j) := by simp only [map_add]; ring
        _ = _ := by rw [hcoefj, map_mul]; ring

/-- Exponential Gudermannian factor identity
$e^{i \arctan(\sinh(2x))} = (1 + i \sinh(2x)) / \cosh(2x)$ for all $x \in \mathbb{R}$. -/
theorem cexp_I_mul_arctan_sinh (x : ℝ) :
    Complex.exp (Complex.I * (Real.arctan (Real.sinh (2 * x)) : ℂ)) =
      (1 + Complex.I * (Real.sinh (2 * x) : ℂ)) / (Real.cosh (2 * x) : ℂ) := by
  have hcos : Real.cos (Real.arctan (Real.sinh (2 * x))) = (Real.cosh (2 * x))⁻¹ := by
    rw [Real.cos_arctan, one_div]
    congr 1
    have hsq : 1 + Real.sinh (2 * x) ^ 2 = Real.cosh (2 * x) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (2 * x)]
    rw [hsq, Real.sqrt_sq (Real.cosh_pos (2 * x)).le]
  have hsin : Real.sin (Real.arctan (Real.sinh (2 * x))) =
      Real.sinh (2 * x) / Real.cosh (2 * x) := by
    rw [Real.sin_arctan]
    congr 1
    have hsq : 1 + Real.sinh (2 * x) ^ 2 = Real.cosh (2 * x) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (2 * x)]
    rw [hsq, Real.sqrt_sq (Real.cosh_pos (2 * x)).le]
  rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    hcos, hsin]
  have hc : (Real.cosh (2 * x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (2 * x)).ne'
  push_cast
  field_simp [hc]

/-- Pointwise derivative of $y \mapsto \psi_{\alpha,\beta}^0(y)\, P(i \sinh(2y))$ for arbitrary
parameters $\alpha, \beta, N \in \mathbb{C}$ and any polynomial $P \in \mathbb{C}[X]$. -/
theorem hasDerivAt_ground_mul_poly (α β N : ℂ) (P : ℂ[X]) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ (scarfGroundState α β N).val y * P.eval (Complex.I * Real.sinh (2 * y)))
      (-(α / Real.cosh (2 * x) + (β - 1) * Real.tanh (2 * x)) *
          ((scarfGroundState α β N).val x * P.eval (Complex.I * Real.sinh (2 * x))) +
        (scarfGroundState α β N).val x *
          (2 * Complex.I * (Real.cosh (2 * x) : ℂ) *
            P.derivative.eval (Complex.I * Real.sinh (2 * x)))) x := by
  have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have hsinh : HasDerivAt (fun y : ℝ ↦ Complex.I * (Real.sinh (2 * y) : ℂ))
      (2 * Complex.I * (Real.cosh (2 * x) : ℂ)) x := by
    have hsinhr : HasDerivAt (fun y : ℝ ↦ Real.sinh (2 * y)) (Real.cosh (2 * x) * 2) x := by
      simpa only [Function.comp_def] using h2.sinh
    have hs := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hsinhr
    refine (hs.const_mul Complex.I).congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  have hP : HasDerivAt (fun y : ℝ ↦ P.eval (Complex.I * (Real.sinh (2 * y) : ℂ)))
      (P.derivative.eval (Complex.I * (Real.sinh (2 * x) : ℂ)) *
        (2 * Complex.I * (Real.cosh (2 * x) : ℂ))) x := by
    have hf :=
      (P.hasDerivAt (Complex.I * (Real.sinh (2 * x) : ℂ))).hasFDerivAt.restrictScalars ℝ
    have hcomp : HasDerivAt (fun y : ℝ ↦ P.eval (Complex.I * (Real.sinh (2 * y) : ℂ)))
        ((2 * Complex.I * (Real.cosh (2 * x) : ℂ)) •
          (P.derivative.eval (Complex.I * (Real.sinh (2 * x) : ℂ)))) x := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply] using hf.comp_hasDerivAt x hsinh
    exact hcomp.congr_deriv (by rw [smul_eq_mul, mul_comm])
  refine ((hasDerivAt_scarfGroundState α β N x).mul hP).congr_deriv ?_
  ring

/-- Factorization of `scarfEigenfun` as the ground state `scarfGroundState` (with scaled constant
$N i^n$) times the Jacobi polynomial evaluated at $i \sinh(2x)$. -/
theorem val_scarfEigenfun_eq_ground_mul_poly (α β : ℂ) (n : ℕ) (N : ℂ) (x : ℝ) :
    (scarfEigenfun α β n N).val x =
      (scarfGroundState α β (N * Complex.I ^ n)).val x *
        (Polynomial.jacobiPoly ℂ (-Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2)
          (Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2) n).eval
            (Complex.I * (Real.sinh (2 * x) : ℂ)) := by
  rw [val_scarfEigenfun_apply, val_scarfGroundState_eq_gudermannian,
    gudermannian_two_mul_eq_arctan_sinh]
  have hlog : -((β - 1) / 2) = (-β + 1) / 2 := by ring
  rw [hlog]; ring

/-- Pointwise derivative of `scarfEigenfun` via `hasDerivAt_ground_mul_poly`. -/
theorem deriv_scarfEigenfun_val (α β : ℂ) (n : ℕ) (N : ℂ) (x : ℝ) :
    deriv (scarfEigenfun α β n N).val x =
      -(α / Real.cosh (2 * x) + (β - 1) * Real.tanh (2 * x)) *
          ((scarfGroundState α β (N * Complex.I ^ n)).val x *
            (Polynomial.jacobiPoly ℂ (-Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2)
              (Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2) n).eval
                (Complex.I * Real.sinh (2 * x))) +
        (scarfGroundState α β (N * Complex.I ^ n)).val x *
          (2 * Complex.I * (Real.cosh (2 * x) : ℂ) *
            (Polynomial.jacobiPoly ℂ (-Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2)
              (Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2) n).derivative.eval
                (Complex.I * Real.sinh (2 * x))) := by
  have hfn : (scarfEigenfun α β n N).val = fun y : ℝ ↦
      (scarfGroundState α β (N * Complex.I ^ n)).val y *
        (Polynomial.jacobiPoly ℂ (-Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2)
          (Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2) n).eval
            (Complex.I * Real.sinh (2 * y)) :=
    funext (val_scarfEigenfun_eq_ground_mul_poly α β n N)
  rw [hfn, (hasDerivAt_ground_mul_poly α β (N * Complex.I ^ n) _ x).deriv]

/-- Lowering action of $A_{\alpha,\beta}^-$ on $\psi_{\alpha,\beta}^0$ for all
$\alpha, \beta, N \in \mathbb{C}$. -/
theorem realShiftMinus_scarfEigenfun_zero (α β N : ℂ) :
    realShiftMinus α β (scarfEigenfun α β 0 N) = 0 := by
  rw [scarfEigenfun_zero, realShiftMinus_scarfGroundState]

/-- Lowering action of $A_{\alpha,\beta}^-$ on $\psi_{\alpha,\beta}^{n+1}$:
$A_{\alpha,\beta}^- \psi_{\alpha,\beta}^{n+1} = (\beta - 2 - n) \psi_{\alpha,\beta-2}^n$
for all $\alpha, \beta, N \in \mathbb{C}$ and $n \in \mathbb{N}$. -/
theorem realShiftMinus_scarfEigenfun_succ (α β : ℂ) (n : ℕ) (N : ℂ) :
    realShiftMinus α β (scarfEigenfun α β (n + 1) N) =
      (β - 2 - (n : ℂ)) • scarfEigenfun α (β - 2) n N := by
  refine smoothFun_ext fun x ↦ ?_
  rw [val_realShiftMinus_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
  let μ : ℂ := -Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2
  let ν : ℂ := Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2
  have hfn : (scarfEigenfun α β (n + 1) N).val = fun y : ℝ ↦
      (scarfGroundState α β (N * Complex.I ^ (n + 1))).val y *
        (Polynomial.jacobiPoly ℂ μ ν (n + 1)).eval (Complex.I * Real.sinh (2 * y)) :=
    funext (val_scarfEigenfun_eq_ground_mul_poly α β (n + 1) N)
  rw [hfn, (hasDerivAt_ground_mul_poly α β (N * Complex.I ^ (n + 1)) _ x).deriv,
    deriv_jacobiPoly_eq ℂ μ ν n]
  have hμ1 : μ + 1 = -Complex.I * (α / 2) - (β - 2 - 1) / 2 - 1 / 2 := by dsimp [μ]; ring
  have hν1 : ν + 1 = Complex.I * (α / 2) - (β - 2 - 1) / 2 - 1 / 2 := by dsimp [ν]; ring
  have hc : ((n : ℂ) + 2 + μ + ν) / 2 = -((β - 2 - (n : ℂ)) / 2) := by dsimp [μ, ν]; ring
  have hcosh : (scarfGroundState α β (N * Complex.I ^ (n + 1))).val x * (Real.cosh (2 * x) : ℂ) =
      Complex.I * (scarfGroundState α (β - 2) (N * Complex.I ^ n)).val x := by
    rw [val_scarfGroundState_eq_gudermannian, val_scarfGroundState_eq_gudermannian]
    have hexp : Complex.exp (((-β + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) *
        (Real.cosh (2 * x) : ℂ) =
        Complex.exp (((-(β - 2) + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) := by
      have hc_pos : 0 < Real.cosh (2 * x) := Real.cosh_pos (2 * x)
      have hlog : (Real.cosh (2 * x) : ℂ) = Complex.exp (Real.log (Real.cosh (2 * x)) : ℂ) := by
        rw [← Complex.ofReal_exp, Real.exp_log hc_pos]
      nth_rw 1 [hlog]
      rw [← Complex.exp_add]
      congr 1; ring
    rw [pow_succ]
    calc N * (Complex.I ^ n * Complex.I) *
          Complex.exp (-(α / 2) * (Real.gudermannian (2 * x) : ℂ)) *
          Complex.exp (((-β + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) *
          (Real.cosh (2 * x) : ℂ)
        = Complex.I * (N * Complex.I ^ n *
            Complex.exp (-(α / 2) * (Real.gudermannian (2 * x) : ℂ)) *
            (Complex.exp (((-β + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) *
              (Real.cosh (2 * x) : ℂ))) := by ring
      _ = _ := by rw [hexp]
  rw [hμ1, hν1, hc, eval_mul, eval_C]
  have hsimp : -(α / (Real.cosh (2 * x) : ℂ) + (β - 1) * (Real.tanh (2 * x) : ℂ)) *
        ((scarfGroundState α β (N * Complex.I ^ (n + 1))).val x *
          (Polynomial.jacobiPoly ℂ μ ν (n + 1)).eval (Complex.I * Real.sinh (2 * x))) +
      (scarfGroundState α β (N * Complex.I ^ (n + 1))).val x *
        (2 * Complex.I * (Real.cosh (2 * x) : ℂ) *
          (-((β - 2 - (n : ℂ)) / 2) *
            (Polynomial.jacobiPoly ℂ (-Complex.I * (α / 2) - (β - 2 - 1) / 2 - 1 / 2)
              (Complex.I * (α / 2) - (β - 2 - 1) / 2 - 1 / 2) n).eval
                (Complex.I * Real.sinh (2 * x)))) +
      (α / (Real.cosh (2 * x) : ℂ) + (β - 1) * (Real.tanh (2 * x) : ℂ)) *
        ((scarfGroundState α β (N * Complex.I ^ (n + 1))).val x *
          (Polynomial.jacobiPoly ℂ μ ν (n + 1)).eval (Complex.I * Real.sinh (2 * x))) =
      -((β - 2 - (n : ℂ)) * Complex.I) *
        ((scarfGroundState α β (N * Complex.I ^ (n + 1))).val x * (Real.cosh (2 * x) : ℂ)) *
        (Polynomial.jacobiPoly ℂ (-Complex.I * (α / 2) - (β - 2 - 1) / 2 - 1 / 2)
          (Complex.I * (α / 2) - (β - 2 - 1) / 2 - 1 / 2) n).eval
            (Complex.I * Real.sinh (2 * x)) := by ring
  rw [hsimp, hcosh, val_scarfEigenfun_eq_ground_mul_poly]
  linear_combination -(β - 2 - (n : ℂ)) *
    ((scarfGroundState α (β - 2) (N * Complex.I ^ n)).val x *
      (Polynomial.jacobiPoly ℂ (-Complex.I * (α / 2) - (β - 2 - 1) / 2 - 1 / 2)
        (Complex.I * (α / 2) - (β - 2 - 1) / 2 - 1 / 2) n).eval
          (Complex.I * Real.sinh (2 * x))) * Complex.I_sq

private lemma realShiftPlus_ground_poly_algebra (α β g P dP s c : ℂ)
    (hc : c ≠ 0) (ht : ℂ) (hht : ht = s / c) :
    -(-(α / c + (β - 1) * ht) * (g * P) + g * (2 * Complex.I * c * dP)) +
      (α / c + (β + 2 - 1) * ht) * (g * P) =
      (-2 * Complex.I * (g / c)) *
        (c ^ 2 * dP + (Complex.I * α - -β * (Complex.I * s)) * P) := by
  subst hht
  field_simp [hc]
  calc g * (-(-((α + (β - 1) * s) * P) + c ^ 2 * 2 * Complex.I * dP) + P * (α + s * (β + 2 - 1)))
      = -2 * Complex.I * c ^ 2 * g * dP + 2 * α * g * P + 2 * β * s * g * P := by ring
    _ = -2 * Complex.I * c ^ 2 * g * dP - 2 * Complex.I ^ 2 * α * g * P -
        2 * Complex.I ^ 2 * β * s * g * P := by rw [Complex.I_sq]; ring
    _ = -(g * 2 * Complex.I * (c ^ 2 * dP + P * Complex.I * (α - -(β * s)))) := by ring

/-- Raising action of $A_{\alpha,\beta+2}^+$ on $\psi_{\alpha,\beta}^n$:
$A_{\alpha,\beta+2}^+ \psi_{\alpha,\beta}^n = 4(n + 1) \psi_{\alpha,\beta+2}^{n+1}$
for all $\alpha, \beta, N \in \mathbb{C}$ and $n \in \mathbb{N}$. -/
theorem realShiftPlus_scarfEigenfun (α β : ℂ) (n : ℕ) (N : ℂ) :
    realShiftPlus α (β + 2) (scarfEigenfun α β n N) =
      (4 * ((n : ℂ) + 1)) • scarfEigenfun α (β + 2) (n + 1) N := by
  refine smoothFun_ext fun x ↦ ?_
  rw [val_realShiftPlus_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
  let μ : ℂ := -Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2
  let ν : ℂ := Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2
  rw [deriv_scarfEigenfun_val, val_scarfEigenfun_eq_ground_mul_poly]
  have hshift := congrArg (eval (Complex.I * (Real.sinh (2 * x) : ℂ)))
    (jacobiPoly_shift_up_aux ℂ μ ν n)
  have hsq : 1 - (Complex.I * (Real.sinh (2 * x) : ℂ)) ^ 2 = (Real.cosh (2 * x) : ℂ) ^ 2 := by
    have hid : (Real.cosh (2 * x) : ℂ) ^ 2 - (Real.sinh (2 * x) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq (2 * x)
    linear_combination -hid - (Real.sinh (2 * x) : ℂ) ^ 2 * Complex.I_sq
  have hc : (Real.cosh (2 * x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (2 * x)).ne'
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C, eval_neg] at hshift
  rw [hsq] at hshift
  have hμ_sub : μ - 1 = -Complex.I * (α / 2) - (β + 2 - 1) / 2 - 1 / 2 := by dsimp [μ]; ring
  have hν_sub : ν - 1 = Complex.I * (α / 2) - (β + 2 - 1) / 2 - 1 / 2 := by dsimp [ν]; ring
  have hνμ : ν - μ = Complex.I * α := by dsimp [μ, ν]; ring
  have hμν : μ + ν = -β := by dsimp [μ, ν]; ring
  rw [hμ_sub, hν_sub, hνμ, hμν] at hshift
  have hcosh : (scarfGroundState α β (N * Complex.I ^ n)).val x / (Real.cosh (2 * x) : ℂ) =
      -Complex.I * (scarfGroundState α (β + 2) (N * Complex.I ^ (n + 1))).val x := by
    rw [val_scarfGroundState_eq_gudermannian, val_scarfGroundState_eq_gudermannian]
    have hexp : Complex.exp (((-β + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) /
        (Real.cosh (2 * x) : ℂ) =
        Complex.exp (((-(β + 2) + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) := by
      have hc_pos : 0 < Real.cosh (2 * x) := Real.cosh_pos (2 * x)
      have hlog : ((Real.cosh (2 * x) : ℂ))⁻¹ =
          Complex.exp (-(Real.log (Real.cosh (2 * x)) : ℂ)) := by
        rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hc_pos]
      rw [div_eq_mul_inv, hlog, ← Complex.exp_add]
      congr 1; ring
    rw [pow_succ]
    have hI2 : -Complex.I * Complex.I = 1 := by linear_combination -Complex.I_sq
    calc N * Complex.I ^ n * Complex.exp (-(α / 2) * (Real.gudermannian (2 * x) : ℂ)) *
          Complex.exp (((-β + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) /
          (Real.cosh (2 * x) : ℂ)
        = (-Complex.I * Complex.I) * (N * Complex.I ^ n *
            Complex.exp (-(α / 2) * (Real.gudermannian (2 * x) : ℂ)) *
            (Complex.exp (((-β + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) /
              (Real.cosh (2 * x) : ℂ))) := by
            rw [hI2, one_mul]; ring
      _ = _ := by rw [hexp]; ring
  rw [val_scarfEigenfun_eq_ground_mul_poly]
  have htanh : (Real.tanh (2 * x) : ℂ) = (Real.sinh (2 * x) : ℂ) / (Real.cosh (2 * x) : ℂ) := by
    rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]
  have hmain := realShiftPlus_ground_poly_algebra α β
    ((scarfGroundState α β (N * Complex.I ^ n)).val x)
    ((Polynomial.jacobiPoly ℂ μ ν n).eval (Complex.I * (Real.sinh (2 * x) : ℂ)))
    ((Polynomial.jacobiPoly ℂ μ ν n).derivative.eval (Complex.I * (Real.sinh (2 * x) : ℂ)))
    (Real.sinh (2 * x) : ℂ) (Real.cosh (2 * x) : ℂ) hc (Real.tanh (2 * x) : ℂ) htanh
  rw [hmain, hshift, hcosh]
  calc (-2 * Complex.I *
          (-Complex.I * (scarfGroundState α (β + 2) (N * Complex.I ^ (n + 1))).val x)) *
        (-(2 * ((n : ℂ) + 1)) *
          (Polynomial.jacobiPoly ℂ (-Complex.I * (α / 2) - (β + 2 - 1) / 2 - 1 / 2)
            (Complex.I * (α / 2) - (β + 2 - 1) / 2 - 1 / 2) (n + 1)).eval
              (Complex.I * (Real.sinh (2 * x) : ℂ)))
      = -(Complex.I ^ 2) * (4 * ((n : ℂ) + 1) *
          ((scarfGroundState α (β + 2) (N * Complex.I ^ (n + 1))).val x *
            (Polynomial.jacobiPoly ℂ (-Complex.I * (α / 2) - (β + 2 - 1) / 2 - 1 / 2)
              (Complex.I * (α / 2) - (β + 2 - 1) / 2 - 1 / 2) (n + 1)).eval
                (Complex.I * (Real.sinh (2 * x) : ℂ)))) := by ring
    _ = _ := by rw [Complex.I_sq]; ring

end Papers.arxiv_2309_06044
