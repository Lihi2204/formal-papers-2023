module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinjie Gao, Haibin Kan, Yuan Li, Jiahua Xu,
   Qichun Wang, "Trace Monomial Boolean Functions with Large High-Order Nonlinearities",
   arXiv:2309.11229 (v1), https://arxiv.org/abs/2309.11229. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11229.HigherOrder
public import Papers.arxiv_2309_11229.WeilAndQuartic

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Order Nonlinearity Lower Bounds for the Inverse Function $\mathrm{tr}_n(x^{2^n-2})$

Formalizes Section 5 (Part 2) and Appendix C of `arXiv:2309.11229v1` on the $r$-th order
nonlinearity of $f_{\mathrm{inv}}(x) = \mathrm{tr}_n(x^{2^n-2})$:

- `invFunc`, `invFunc_eq_absTrace_inv`, `nonlinearityOrder_invFunc_eq_zero_of_finrank_eq_one`.
- `nonlinearityOrder_invFunc_r_one`, `nonlinearityOrder_invFunc_r_two`: sharp `r = 1, 2` bounds.
- `nonlinearityOrder_invFunc_r_three`: third-order bound (`Proposition \ref{nl3_lower_bound}`).
- `nonlinearityOrder_invFunc_rec`, `finvBound`, `nonlinearityOrder_invFunc_ge_finvBound`:
  Carlet's recursive lower bound (`Proposition \ref{nlr_lower_bound}`).
- `finvBound_le`: closed-form upper bound on `finvBound n r` (`Lemma \ref{l_r_bound}`).
- `nonlinearityOrder_invFunc_ge`: main lower bound for `r = 1 ∨ 3 ≤ r`
  (`Theorem \ref{finv_nlr_lowerbound}` / `Theorem \ref{thm:inverse_lb}`).
-/

public section

open Finset

namespace Papers.arxiv_2309_11229

/-! ### 1. The inverse Boolean function and degenerate `n = 1` behavior -/

section InverseDefinition

private lemma charP_two_inv {F : Type*} [Field F] [Algebra (ZMod 2) F] : CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2

/-- The inverse Boolean function $f_{\mathrm{inv}}(x) = \mathrm{tr}_n(x^{2^n-2})$ on `F`. -/
noncomputable def invFunc (F : Type*) [Field F] [Algebra (ZMod 2) F] (x : F) : ZMod 2 :=
  absTrace F (x ^ (2 ^ Module.finrank (ZMod 2) F - 2))

/-- Definitional unfolding of `invFunc`. -/
lemma invFunc_def (F : Type*) [Field F] [Algebra (ZMod 2) F] :
    invFunc F = fun x : F ↦ absTrace F (x ^ (2 ^ Module.finrank (ZMod 2) F - 2)) := by
  ext x; rw [invFunc]

/-- Pointwise evaluation of `invFunc`. -/
@[simp] lemma invFunc_apply (F : Type*) [Field F] [Algebra (ZMod 2) F] (x : F) :
    invFunc F x = absTrace F (x ^ (2 ^ Module.finrank (ZMod 2) F - 2)) := by rw [invFunc]

/-- For `2 ≤ Module.finrank (ZMod 2) F`, `invFunc F x = absTrace F x⁻¹` (`0⁻¹ = 0`). -/
theorem invFunc_eq_absTrace_inv {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hn : 2 ≤ Module.finrank (ZMod 2) F) (x : F) : invFunc F x = absTrace F x⁻¹ := by
  let _ := Fintype.ofFinite F; set n := Module.finrank (ZMod 2) F
  have hpow4 : 4 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hn)
  rw [invFunc_apply]; change absTrace F (x ^ (2 ^ n - 2)) = absTrace F x⁻¹
  rcases eq_or_ne x 0 with rfl | hx
  · rw [inv_zero, zero_pow (by omega)]
  · have h1 : x ^ (2 ^ n - 1) = 1 :=
      BooleanFunction.card_eq_two_pow_finrank F ▸ FiniteField.pow_card_sub_one_eq_one x hx
    exact congrArg (absTrace F) (mul_right_cancel₀ hx (by
      rw [inv_mul_cancel₀ hx, ← pow_succ, show 2 ^ n - 2 + 1 = 2 ^ n - 1 by omega, h1]))

/-- When `Module.finrank (ZMod 2) F = 1`, `invFunc F` is identically `1`. -/
theorem invFunc_eq_one_of_finrank_eq_one {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hn : Module.finrank (ZMod 2) F = 1) (x : F) : invFunc F x = 1 := by
  have _ : Module.Finite (ZMod 2) F := Module.finite_of_finrank_pos (by omega)
  have _ : Finite F := Finite.of_equiv _ (Module.finBasis (ZMod 2) F).equivFun.symm.toEquiv
  rw [invFunc_apply, hn, show 2 ^ 1 - 2 = 0 by rfl, pow_zero]
  exact (algebraMap (ZMod 2) F).injective (by
    rw [algebraMap_absTrace_eq_sum_pow, hn, Finset.sum_range_one, pow_zero, pow_one, map_one])

/-- When `Module.finrank (ZMod 2) F = 1`, `nl_r(invFunc F) = 0` for all `r ≥ 0`. -/
theorem nonlinearityOrder_invFunc_eq_zero_of_finrank_eq_one {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hn : Module.finrank (ZMod 2) F = 1) {r : ℤ} (hr : 0 ≤ r) :
    nonlinearityOrder F r (invFunc F) = 0 := by
  rw [show invFunc F = fun _ ↦ (1 : ZMod 2) from funext (invFunc_eq_one_of_finrank_eq_one hn)]
  exact Nat.le_zero.mp ((nonlinearityOrder_le_hammingDist (f := fun _ : F ↦ 1)
    (const_mem_rmCodeOver F hr 1)).trans_eq (hammingDist_self _))

end InverseDefinition

/-! ### 2. First-, second-, and third-order bounds (`r = 1, 2, 3`) -/

section LowOrderBounds

private lemma sqrt_card_eq_two_rpow {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] :
    Real.sqrt (Fintype.card F) = (2 : ℝ) ^ ((Module.finrank (ZMod 2) F : ℝ) / 2) := by
  rw [show (Fintype.card F : ℝ) = (2 : ℝ) ^ Module.finrank (ZMod 2) F from
      by exact_mod_cast BooleanFunction.card_eq_two_pow_finrank F,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul two_pos.le]; congr 1; ring
private lemma two_rpow_half_sq (n : ℕ) : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ n := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast _ n]
  congr 1; push_cast; ring
private lemma two_pow_mul_rpow (n : ℕ) (a : ℝ) :
    (2 : ℝ) ^ n * (2 : ℝ) ^ a = (2 : ℝ) ^ ((n : ℝ) + a) := by
  rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add two_pos]
private lemma half_mul_two_rpow (a : ℝ) : (1 / 2 : ℝ) * (2 : ℝ) ^ a = (2 : ℝ) ^ (a - 1) := by
  rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add two_pos]; congr 1; ring
private lemma three_half_mul_two_rpow (a : ℝ) :
    (3 / 2 : ℝ) * (2 : ℝ) ^ a = 3 * (2 : ℝ) ^ (a - 1) := by
  rw [show (3 / 2 : ℝ) = 3 * (2 : ℝ) ^ (-1 : ℝ) by norm_num, mul_assoc, ← Real.rpow_add two_pos]
  congr 2; ring
private lemma two_rpow_neg_half_sq : ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 = 1 / 2 := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul two_pos.le]; norm_num
private lemma two_pow_eq_four_mul {n : ℕ} (hn : 2 ≤ n) : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
  rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ ((n - 2) + 2) by congr 1; omega, pow_add]; ring
private lemma two_rpow_le_mul {a b c : ℝ} (h : a ≤ b + c) :
    (2 : ℝ) ^ a ≤ (2 : ℝ) ^ c * (2 : ℝ) ^ b :=
  (Real.rpow_le_rpow_of_exponent_le (by norm_num) h).trans_eq
    (by rw [Real.rpow_add two_pos, mul_comm])
private lemma sqrt_two_rpow_three_le {α₀ α₁ α₂ c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    Real.sqrt ((2 : ℝ) ^ α₀ + c₁ * (2 : ℝ) ^ α₁ + c₂ * (2 : ℝ) ^ α₂) ≤
      (2 : ℝ) ^ (α₀ / 2) + (c₁ / 2) * (2 : ℝ) ^ (α₁ - α₀ / 2) +
        (c₂ / 2) * (2 : ℝ) ^ (α₂ - α₀ / 2) := by
  have hs := sqrt_add_sum_two_rpow_le (Finset.univ : Finset Bool) (c₀ := 1) (α₀ := α₀)
    (c := fun b ↦ if b then c₁ else c₂) (α := fun b ↦ if b then α₁ else α₂) one_pos
    fun b _ ↦ by cases b <;> assumption
  simpa [Fintype.sum_bool, add_assoc] using hs

private lemma nonlinearityOrder_invFunc_of_deriv_ge {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r : ℤ} (hr : 1 ≤ r) {L : ℝ}
    (hL : ∀ a : F, a ≠ 0 → L ≤ nonlinearityOrder F (r - 1) (deriv a (invFunc F))) :
    (nonlinearityOrder F r (invFunc F) : ℝ) ≥ (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) -
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (2 * Module.finrank (ZMod 2) F) -
        2 * (((2 : ℝ) ^ Module.finrank (ZMod 2) F - 1) * L)) := by
  classical
  set n := Module.finrank (ZMod 2) F
  have h1 := (Finset.sum_le_sum (s := Finset.univ.erase (0 : F))
    fun a ha ↦ hL a (Finset.mem_erase.mp ha).1).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos (α := F)), Nat.cast_one,
    show (Fintype.card F : ℝ) = (2 : ℝ) ^ n by
      exact_mod_cast BooleanFunction.card_eq_two_pow_finrank F] at h1
  linarith [lower_nonlinearity_of_deriv (r := r) hr (invFunc F),
    Real.sqrt_le_sqrt (by linarith : (2 : ℝ) ^ (2 * n) - 2 * ∑ a : F,
      (nonlinearityOrder F (r - 1) (deriv a (invFunc F)) : ℝ) ≤
      (2 : ℝ) ^ (2 * n) - 2 * (((2 : ℝ) ^ n - 1) * L))]

private lemma firstNonlinearity_ge_of_walsh_le {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {f : F → ZMod 2} {B : ℝ} (hB : ∀ α : F, |walshTransform F f α| ≤ B) :
    (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) - (1 / 2 : ℝ) * B ≤
      (nonlinearityOrder F 1 f : ℝ) := by
  have hw := firstNonlinearity_eq_walsh f
  obtain ⟨α, hα⟩ := exists_abs_walshTransform_eq_maxAbsWalsh F f
  have hle := hB α; rw [hα] at hle; change (nonlinearityOrder F 1 f : ℝ) = _ at hw; linarith

/-- Sharp `r = 1` lower bound on `invFunc F`: `nl_1(f_inv) ≥ 2^(n-1) - 2^(n/2) - 1/2`. -/
theorem nonlinearityOrder_invFunc_r_one {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] :
    (nonlinearityOrder F 1 (invFunc F) : ℝ) ≥
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) -
        (2 : ℝ) ^ ((Module.finrank (ZMod 2) F : ℝ) / 2) - 1 / 2 := by
  have hn : 1 ≤ Module.finrank (ZMod 2) F := Module.finrank_pos (R := ZMod 2) (M := F)
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · rw [nonlinearityOrder_invFunc_eq_zero_of_finrank_eq_one hn1.symm zero_le_one, ← hn1]
    norm_num
    linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · linarith [firstNonlinearity_ge_of_walsh_le (f := invFunc F) fun α ↦ by
      simpa only [← funext (invFunc_eq_absTrace_inv hn2), sqrt_card_eq_two_rpow] using
        abs_walshTransform_inv_le (F := F) α]

/-- Base `r = 1` bound matching `finvBound n 1`:
`nl_1(f_inv) ≥ 2^(n-1) - √((2^n - 1) + 2^(n-2))`. -/
theorem nonlinearityOrder_invFunc_r_one_le_bound {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] :
    (nonlinearityOrder F 1 (invFunc F) : ℝ) ≥
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) -
        Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) F - 1 +
          (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 2)) := by
  have hn : 1 ≤ Module.finrank (ZMod 2) F := Module.finrank_pos (R := ZMod 2) (M := F)
  have h1 := nonlinearityOrder_invFunc_r_one (F := F)
  rcases (by omega : Module.finrank (ZMod 2) F = 1 ∨ Module.finrank (ZMod 2) F = 2 ∨
      Module.finrank (ZMod 2) F = 3 ∨ Module.finrank (ZMod 2) F = 4 ∨
      5 ≤ Module.finrank (ZMod 2) F) with h | h | h | h | hn5
  · rw [nonlinearityOrder_invFunc_eq_zero_of_finrank_eq_one h zero_le_one, h]; norm_num
  · rw [h]; norm_num; linarith [Real.le_sqrt_of_sq_le (by norm_num : (2 : ℝ) ^ 2 ≤ 4),
      Nat.cast_nonneg (α := ℝ) (nonlinearityOrder F 1 (invFunc F))]
  · rw [h] at h1 ⊢; have hsq := two_rpow_half_sq 3; norm_num at hsq
    have hlt : (2 : ℝ) ^ ((3 : ℝ) / 2) < 3 := by
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) by positivity]
    have : (1 : ℝ) ≤ nonlinearityOrder F 1 (invFunc F) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos (α := ℝ).mp (by norm_num at h1; linarith))
    norm_num; linarith [Real.le_sqrt_of_sq_le (by norm_num : (3 : ℝ) ^ 2 ≤ 9)]
  · rw [h] at h1 ⊢
    have : (4 : ℝ) ≤ nonlinearityOrder F 1 (invFunc F) := by
      exact_mod_cast Nat.lt_of_not_ge fun h3 : nonlinearityOrder F 1 (invFunc F) ≤ 3 ↦ by
        have : (nonlinearityOrder F 1 (invFunc F) : ℝ) ≤ 3 := by exact_mod_cast h3
        norm_num [show ((4 : ℕ) : ℝ) / 2 = 2 by norm_num] at h1; linarith
    norm_num; linarith [Real.le_sqrt_of_sq_le (by norm_num : (4 : ℝ) ^ 2 ≤ 19)]
  · set n := Module.finrank (ZMod 2) F
    have hhalf : (2 : ℝ) ^ ((n : ℝ) / 2) + 5 / 4 ≤ (2 : ℝ) ^ (n - 2) := by
      rcases eq_or_lt_of_le hn5 with h5 | hn6
      · rw [← h5]; have hsq := two_rpow_half_sq 5; norm_num at hsq ⊢
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) by positivity]
      · have h1le : (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (2 : ℝ) ^ (n - 3) :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            rw [Nat.cast_sub (by omega)]; push_cast
            linarith [show (6 : ℝ) ≤ n by exact_mod_cast hn6])).trans_eq
            (Real.rpow_natCast (2 : ℝ) (n - 3))
        have h2le : (8 : ℝ) ≤ (2 : ℝ) ^ (n - 3) := by
          exact_mod_cast Nat.pow_le_pow_right two_pos (by omega : 3 ≤ n - 3)
        rw [show (2 : ℝ) ^ (n - 2) = 2 * (2 : ℝ) ^ (n - 3) by
          rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']]; linarith
    linarith [Real.le_sqrt_of_sq_le (by
      linarith [two_rpow_half_sq n, show ((2 : ℝ) ^ ((n : ℝ) / 2) + 1 / 2) ^ 2 =
        ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 + (2 : ℝ) ^ ((n : ℝ) / 2) + 1 / 4 by ring] :
      ((2 : ℝ) ^ ((n : ℝ) / 2) + 1 / 2) ^ 2 ≤ (2 : ℝ) ^ n - 1 + (2 : ℝ) ^ (n - 2))]

private lemma nonlinearityOrder_invFunc_r_two_rad {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hn2 : 2 ≤ Module.finrank (ZMod 2) F) :
    (nonlinearityOrder F 2 (invFunc F) : ℝ) ≥ (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) -
      Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) F *
          (2 : ℝ) ^ ((Module.finrank (ZMod 2) F : ℝ) / 2) +
        (3 / 4 : ℝ) * (2 : ℝ) ^ Module.finrank (ZMod 2) F -
        (2 : ℝ) ^ ((Module.finrank (ZMod 2) F : ℝ) / 2) - 1 / 2) := by
  set n := Module.finrank (ZMod 2) F
  have hfinv : invFunc F = fun x ↦ absTrace F x⁻¹ := funext (invFunc_eq_absTrace_inv hn2)
  have hbase := nonlinearityOrder_invFunc_of_deriv_ge (F := F) (r := 2) (by omega)
    (L := (2 : ℝ) ^ (n - 1) - 2 * (2 : ℝ) ^ ((n : ℝ) / 2) - 1) fun a ha ↦ by
      have h := firstNonlinearity_ge_of_walsh_le (f := deriv a (invFunc F)) fun α ↦ by
        simpa only [← hfinv, sqrt_card_eq_two_rpow] using
          abs_walshTransform_deriv_one_finv_le (F := F) ha α
      rw [show (2 : ℤ) - 1 = 1 by rfl]; linarith
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hrad : (2 : ℝ) ^ (2 * n) - 2 * (((2 : ℝ) ^ n - 1) *
        ((2 : ℝ) ^ (n - 1) - 2 * (2 : ℝ) ^ ((n : ℝ) / 2) - 1)) = 2 ^ 2 * ((2 : ℝ) ^ n *
        (2 : ℝ) ^ ((n : ℝ) / 2) + (3 / 4 : ℝ) * (2 : ℝ) ^ n -
        (2 : ℝ) ^ ((n : ℝ) / 2) - 1 / 2) := by
    rw [show (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← pow_add, two_mul], h2n]; ring
  rw [hrad, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at hbase; linarith

/-- Carlet's sharp `r = 2` bound on `invFunc F` via `abs_walshTransform_deriv_one_finv_le`:
`nl_2(f_inv) ≥ 2^(n-1) - 2^(3n/4) - (1/2) * 2^(n/4)`. -/
theorem nonlinearityOrder_invFunc_r_two {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] :
    (nonlinearityOrder F 2 (invFunc F) : ℝ) ≥ (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) -
      (2 : ℝ) ^ ((3 : ℝ) * (Module.finrank (ZMod 2) F : ℝ) / 4) -
      (1 / 2 : ℝ) * (2 : ℝ) ^ ((Module.finrank (ZMod 2) F : ℝ) / 4) := by
  set n := Module.finrank (ZMod 2) F
  have hn : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · rw [nonlinearityOrder_invFunc_eq_zero_of_finrank_eq_one hn1.symm (by norm_num), ← hn1]
    norm_num; linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) ≤ 3 * 1 / 4), show (0 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) by positivity]
  · have hrad : (2 : ℝ) ^ n * (2 : ℝ) ^ ((n : ℝ) / 2) + (3 / 4 : ℝ) * (2 : ℝ) ^ n -
        (2 : ℝ) ^ ((n : ℝ) / 2) - 1 / 2 ≤
        (2 : ℝ) ^ (3 * (n : ℝ) / 2) + (3 / 4 : ℝ) * (2 : ℝ) ^ (n : ℝ) +
          0 * (2 : ℝ) ^ (0 : ℝ) := by
      rw [two_pow_mul_rpow, show (n : ℝ) + (n : ℝ) / 2 = 3 * (n : ℝ) / 2 by ring,
        Real.rpow_natCast]
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) by positivity]
    have hsq := (Real.sqrt_le_sqrt hrad).trans (sqrt_two_rpow_three_le (by norm_num) le_rfl)
    rw [zero_div, zero_mul, add_zero, show (3 * (n : ℝ) / 2) / 2 = 3 * (n : ℝ) / 4 by ring,
      show (n : ℝ) - 3 * (n : ℝ) / 4 = (n : ℝ) / 4 by ring] at hsq
    linarith [nonlinearityOrder_invFunc_r_two_rad (F := F) hn2,
      show (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 4) by positivity]

/-- `r = 2` bound matching `finvBound n 2`. -/
theorem nonlinearityOrder_invFunc_r_two_le_bound {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] :
    (nonlinearityOrder F 2 (invFunc F) : ℝ) ≥ (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) -
      Real.sqrt (((2 : ℝ) ^ Module.finrank (ZMod 2) F - 1) *
        ((2 : ℝ) ^ ((Module.finrank (ZMod 2) F : ℝ) / 2) + 1) +
        (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 2)) := by
  set n := Module.finrank (ZMod 2) F
  have hn : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · rw [nonlinearityOrder_invFunc_eq_zero_of_finrank_eq_one hn1.symm (by norm_num), ← hn1]
    have hs := Real.le_sqrt_of_sq_le (show (1 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ 1 - 1) *
        ((2 : ℝ) ^ ((1 : ℝ) / 2) + 1) + (2 : ℝ) ^ (1 - 2) by
      norm_num; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) by positivity])
    norm_num at hs ⊢; linarith
  · have h4n : (4 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.pow_le_pow_right two_pos hn2
    have hle := Real.sqrt_le_sqrt (by
      linarith [show ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ ((n : ℝ) / 2) + 1) + (2 : ℝ) ^ (n - 2) =
        (2 : ℝ) ^ n * (2 : ℝ) ^ ((n : ℝ) / 2) + (5 / 4 : ℝ) * (2 : ℝ) ^ n -
          (2 : ℝ) ^ ((n : ℝ) / 2) - 1 by rw [two_pow_eq_four_mul hn2]; ring] :
      (2 : ℝ) ^ n * (2 : ℝ) ^ ((n : ℝ) / 2) + (3 / 4 : ℝ) * (2 : ℝ) ^ n -
        (2 : ℝ) ^ ((n : ℝ) / 2) - 1 / 2 ≤
      ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ ((n : ℝ) / 2) + 1) + (2 : ℝ) ^ (n - 2))
    linarith [nonlinearityOrder_invFunc_r_two_rad (F := F) hn2]

/-- Third-order nonlinearity lower bound (`Proposition \ref{nl3_lower_bound}`):
$\mathrm{nl}_3(f_{\mathrm{inv}}) \ge 2^{n-1} - \frac{1}{2}\sqrt{(2^n - 1)\sqrt{2^{\frac{3n}{2}+3}
+ 3 \cdot 2^{n+1} - 2^{\frac{n}{2}+3} + 16} + 2^n}$. -/
theorem nonlinearityOrder_invFunc_r_three {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] :
    (nonlinearityOrder F 3 (invFunc F) : ℝ) ≥
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) -
        (1 / 2 : ℝ) * Real.sqrt (((2 : ℝ) ^ Module.finrank (ZMod 2) F - 1) *
          Real.sqrt ((2 : ℝ) ^ (3 * (Module.finrank (ZMod 2) F : ℝ) / 2 + 3) +
            3 * (2 : ℝ) ^ (Module.finrank (ZMod 2) F + 1) -
            (2 : ℝ) ^ ((Module.finrank (ZMod 2) F : ℝ) / 2 + 3) + 16) +
          (2 : ℝ) ^ Module.finrank (ZMod 2) F) := by
  classical
  set n := Module.finrank (ZMod 2) F
  have hn : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · rw [nonlinearityOrder_invFunc_eq_zero_of_finrank_eq_one hn1.symm (by norm_num), ← hn1]
    set rad1 : ℝ := (2 : ℝ) ^ (3 * (1 : ℝ) / 2 + 3) + 3 * (2 : ℝ) ^ (1 + 1) -
      (2 : ℝ) ^ ((1 : ℝ) / 2 + 3) + 16
    have hi : (2 : ℝ) ≤ Real.sqrt rad1 := Real.le_sqrt_of_sq_le (by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 : ℝ) / 2 + 3 ≤ 3 * (1 : ℝ) / 2 + 3)
      dsimp only [rad1]; norm_num; linarith)
    have ho : (2 : ℝ) ≤ Real.sqrt (((2 : ℝ) ^ 1 - 1) * Real.sqrt rad1 + (2 : ℝ) ^ 1) :=
      Real.le_sqrt_of_sq_le (by norm_num; linarith)
    dsimp only [rad1] at ho; norm_num at ho ⊢; linarith
  · let rad : ℝ := (2 : ℝ) ^ (3 * (n : ℝ) / 2 + 3) + 3 * (2 : ℝ) ^ (n + 1) -
      (2 : ℝ) ^ ((n : ℝ) / 2 + 3) + 16
    have hfinv : invFunc F = fun x ↦ absTrace F x⁻¹ := funext (invFunc_eq_absTrace_inv hn2)
    have hzero : Real.sqrt ((2 : ℝ) ^ (2 * n) - 2 * ∑ b : F,
        (nonlinearityOrder F (3 - 2) (deriv 0 (deriv b (invFunc F))) : ℝ)) = (2 : ℝ) ^ n := by
      rw [Finset.sum_eq_zero fun _ _ ↦ by
        rw [deriv_zero, show (3 : ℤ) - 2 = 1 by rfl, Nat.cast_eq_zero,
          Nat.le_zero.mp ((nonlinearityOrder_le_hammingDist
            (Submodule.zero_mem _)).trans_eq (hammingDist_self _))],
        mul_zero, sub_zero, show (2 : ℝ) ^ (2 * n) = ((2 : ℝ) ^ n) ^ 2 by rw [mul_comm, pow_mul],
        Real.sqrt_sq (by positivity)]
    have hnonzero : ∀ a ∈ Finset.univ.erase (0 : F),
        Real.sqrt ((2 : ℝ) ^ (2 * n) - 2 * ∑ b : F,
          (nonlinearityOrder F (3 - 2) (deriv a (deriv b (invFunc F))) : ℝ)) ≤
        Real.sqrt rad := fun a ha ↦ by
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      set T : Finset F := (Finset.univ.erase (0 : F)).erase a
      have hT_card : #T = 2 ^ n - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          BooleanFunction.card_eq_two_pow_finrank]; rfl
      have hT : ∀ b ∈ T, (2 : ℝ) ^ (n - 1) - 4 * (2 : ℝ) ^ ((n : ℝ) / 2) - 2 ≤
          (nonlinearityOrder F 1 (deriv a (deriv b (invFunc F))) : ℝ) := fun b hb ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hb
        linarith [firstNonlinearity_ge_of_walsh_le (f := deriv a (deriv b (invFunc F))) fun α ↦ by
          simpa only [← deriv_comm a b, ← hfinv, sqrt_card_eq_two_rpow] using
            abs_walshTransform_deriv_two_finv_le (F := F) ha0 hb.2.1 hb.1 α]
      have hsum_b := (Finset.sum_le_sum hT).trans (Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) fun _ _ _ ↦ Nat.cast_nonneg _)
      rw [Finset.sum_const, nsmul_eq_mul, hT_card,
        Nat.cast_sub (le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hn))] at hsum_b
      push_cast at hsum_b
      have h32 : (2 : ℝ) ^ (3 * (n : ℝ) / 2 + 3) =
          8 * ((2 : ℝ) ^ n * (2 : ℝ) ^ ((n : ℝ) / 2)) := by
        rw [Real.rpow_add two_pos, two_pow_mul_rpow,
          show (n : ℝ) + (n : ℝ) / 2 = 3 * (n : ℝ) / 2 by ring]; norm_num; ring
      have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
      have hexp : (2 : ℝ) ^ (2 * n) - 2 * (((2 : ℝ) ^ n - 2) *
          ((2 : ℝ) ^ (n - 1) - 4 * (2 : ℝ) ^ ((n : ℝ) / 2) - 2)) =
          rad - (2 : ℝ) ^ ((n : ℝ) / 2 + 3) - 24 := by
        dsimp only [rad]
        rw [show (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← pow_add, two_mul], h32,
          pow_succ', show (2 : ℝ) ^ ((n : ℝ) / 2 + 3) = 8 * (2 : ℝ) ^ ((n : ℝ) / 2) by
            rw [Real.rpow_add two_pos]; norm_num; ring, h2n]; ring
      refine Real.sqrt_le_sqrt ?_; rw [show (3 : ℤ) - 2 = 1 by rfl]
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + 3) by positivity]
    have hle := Finset.sum_le_sum hnonzero
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos (α := F)), Nat.cast_one,
      show (Fintype.card F : ℝ) = (2 : ℝ) ^ n by
        exact_mod_cast BooleanFunction.card_eq_two_pow_finrank F] at hle
    have hsum_a : ∑ a : F, Real.sqrt ((2 : ℝ) ^ (2 * n) - 2 * ∑ b : F,
          (nonlinearityOrder F (3 - 2) (deriv a (deriv b (invFunc F))) : ℝ)) ≤
        ((2 : ℝ) ^ n - 1) * Real.sqrt rad + (2 : ℝ) ^ n := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), hzero, add_comm]
      exact add_le_add hle le_rfl
    dsimp only [rad] at hsum_a
    linarith [lower_nonlinearity_two_steps (r := 3) (by omega) (invFunc F),
      Real.sqrt_le_sqrt hsum_a]

end LowOrderBounds

/-! ### 3. Carlet's recursive step and `finvBound` (`Proposition \ref{nlr_lower_bound}`) -/

section CarletRecursion

private lemma exists_linear_rightInv_sq_add_self {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] :
    ∃ s : F →ₗ[ZMod 2] F, ∀ u : F, absTrace F u = 0 → (s u) ^ 2 + s u = u := by
  have _ : CharP F 2 := charP_two_inv (F := F)
  let φ : F →ₗ[ZMod 2] F :=
    { toFun := fun z ↦ z ^ 2 + z
      map_add' := fun x y ↦ by linear_combination x * y * (CharTwo.two_eq_zero : (2 : F) = 0)
      map_smul' := fun c _ ↦ by
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl <;> simp }
  obtain ⟨W, hKW⟩ := Submodule.exists_isCompl (LinearMap.ker φ)
  have hinj : Function.Injective (φ.domRestrict W) := (injective_iff_map_eq_zero _).mpr
    fun ⟨w, hw⟩ h0 ↦ Subtype.ext ((Submodule.mem_bot (R := ZMod 2)).mp
      (hKW.inf_eq_bot ▸ (⟨h0, hw⟩ : w ∈ LinearMap.ker φ ⊓ W)))
  have hrange : LinearMap.range (φ.domRestrict W) = LinearMap.ker (absTraceLinearMap F) := by
    ext u; rw [LinearMap.mem_range, LinearMap.mem_ker, absTraceLinearMap_apply,
      ← exists_sq_add_self_eq_iff]
    refine ⟨fun ⟨⟨w, _⟩, h⟩ ↦ ⟨w, h⟩, fun ⟨z, hz⟩ ↦ ?_⟩
    obtain ⟨k, hk, w, hw, rfl⟩ :=
      Submodule.mem_sup.mp (hKW.sup_eq_top ▸ trivial : z ∈ LinearMap.ker φ ⊔ W)
    have hadd := φ.map_add k w; rw [(hk : φ k = 0), zero_add] at hadd
    exact ⟨⟨w, hw⟩, hadd.symm.trans hz⟩
  obtain ⟨w₀, hw₀⟩ := absTrace_surjective F (1 : ZMod 2)
  let π : F →ₗ[ZMod 2] LinearMap.range (φ.domRestrict W) := LinearMap.codRestrict _
    { toFun := fun u ↦ u + absTrace F u • w₀
      map_add' := fun _ _ ↦ by rw [absTrace_add, add_smul]; ring
      map_smul' := fun _ _ ↦ by rw [absTrace_smul, smul_add, ← mul_smul]; rfl }
    fun u ↦ by
      rw [hrange, LinearMap.mem_ker, absTraceLinearMap_apply]
      change absTrace F (u + absTrace F u • w₀) = 0
      rw [absTrace_add, absTrace_smul, hw₀, mul_one, CharTwo.add_self_eq_zero]
  let e := LinearEquiv.ofInjective (φ.domRestrict W) hinj
  exact ⟨W.subtype.comp (e.symm.toLinearMap.comp π), fun u hu ↦
    (congrArg Subtype.val (e.apply_symm_apply (π u))).trans
      (by change u + absTrace F u • w₀ = u; rw [hu, zero_smul, add_zero])⟩

private lemma hammingDist_invFunc_comp_sq_add_self_ge {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : 2 ≤ r) {a : F} (ha : a ≠ 0) {g : F → ZMod 2}
    (hg : g ∈ rmCodeOver F ((r : ℤ) - 1)) :
    2 * nonlinearityOrder F ((r : ℤ) - 1) (invFunc F) ≤
      hammingDist (fun z : F ↦ invFunc F (a * (z ^ 2 + z))) g +
        2 ^ (Module.finrank (ZMod 2) F - 1) := by
  classical
  have _ : CharP F 2 := charP_two_inv (F := F)
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  obtain ⟨s, hs⟩ := exists_linear_rightInv_sq_add_self (F := F)
  let L : F →ₗ[ZMod 2] F := s.comp
    { toFun := fun x ↦ a⁻¹ * x, map_add' := fun x y ↦ mul_add a⁻¹ x y
      map_smul' := fun _ _ ↦ by rw [RingHom.id_apply, mul_smul_comm] }
  have hL_sol : ∀ x : F, absTrace F (a⁻¹ * x) = 0 → (L x) ^ 2 + L x = a⁻¹ * x := fun _ ↦ hs _
  set H := {x : F // absTrace F (a⁻¹ * x) = 0}
  have hfib0 : ∀ x : H, a * ((L x.1) ^ 2 + L x.1) = x.1 := fun x ↦ by
    rw [hL_sol x.1 x.2, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have hfib1 : ∀ x : H, a * ((L x.1 + 1) ^ 2 + (L x.1 + 1)) = x.1 := fun x ↦ by
    rw [show (L x.1 + 1) ^ 2 + (L x.1 + 1) = (L x.1) ^ 2 + L x.1 by
      linear_combination (L x.1 + 1) * h2]; exact hfib0 x
  let Φ : H × Bool ≃ F :=
    { toFun := fun p ↦ L p.1.1 + if p.2 then 1 else 0
      invFun := fun z ↦ (⟨a * (z ^ 2 + z), by
        rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul, absTrace_add, absTrace_sq,
          CharTwo.add_self_eq_zero]⟩, decide (z = L (a * (z ^ 2 + z)) + 1))
      left_inv := fun ⟨x, b⟩ ↦ by cases b <;> [ext <;> simp [hfib0 x]; ext <;> simp [hfib1 x]]
      right_inv := fun z ↦ by
        dsimp only; set x := a * (z ^ 2 + z)
        have hax : a⁻¹ * x = z ^ 2 + z := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
        have hsol := hL_sol x (by rw [hax, absTrace_add, absTrace_sq, CharTwo.add_self_eq_zero])
        have hsq : (z + L x) * (z + L x + 1) = 0 := by
          rw [hax] at hsol; linear_combination hsol + (z ^ 2 + z + z * L x) * h2
        rcases mul_eq_zero.mp hsq with h0 | h1
        · have hz0 : z = L x := CharTwo.add_eq_zero.mp h0
          rw [decide_eq_false (fun h ↦ zero_ne_one (by linear_combination h - hz0)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h Bool.false_ne_true), add_zero, ← hz0]
        · have hz1 : z = L x + 1 := CharTwo.add_eq_zero.mp (by linear_combination h1)
          rw [decide_eq_true hz1, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← hz1] }
  have hsum_dist : hammingDist (fun z : F ↦ invFunc F (a * (z ^ 2 + z))) g =
      ∑ x : H, ((if invFunc F x.1 ≠ g (L x.1) then 1 else 0) +
        (if invFunc F x.1 ≠ g (L x.1 + 1) then 1 else 0)) := by
    simp only [hammingDist, Finset.card_filter]
    rw [← Fintype.sum_equiv Φ _ (fun z ↦ if invFunc F (a * (z ^ 2 + z)) ≠ g z then 1 else 0)
      fun _ ↦ rfl, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_bool, show Φ (x, true) = L x.1 + 1 from rfl,
      show Φ (x, false) = L x.1 from by simp [Φ], hfib1 x, hfib0 x, add_comm]
  let lin : F → ZMod 2 := fun x ↦ absTrace F (a⁻¹ * x)
  have hlin_mem : lin ∈ rmCodeOver F ((r : ℤ) - 1) :=
    rmCodeOver_mono F (by omega) (absTrace_mul_mem_rmCodeOver_one a⁻¹)
  have hsum_pair : ∀ G ∈ rmCodeOver F ((r : ℤ) - 1),
      2 * nonlinearityOrder F ((r : ℤ) - 1) (invFunc F) ≤
        2 * (∑ x : H, if invFunc F x.1 ≠ G x.1 then (1 : ℕ) else 0) +
          2 ^ (Module.finrank (ZMod 2) F - 1) := fun G hG ↦ by
    have hadd := add_le_add (nonlinearityOrder_le_hammingDist hG (f := invFunc F))
      (nonlinearityOrder_le_hammingDist (Submodule.add_mem _ hG hlin_mem) (f := invFunc F))
    simp only [hammingDist, Finset.card_filter] at hadd
    rw [← Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : F ↦ absTrace F (a⁻¹ * x) = 0)] at hadd
    have hH : ∑ x ∈ Finset.univ.filter (fun x : F ↦ absTrace F (a⁻¹ * x) = 0),
        ((if invFunc F x ≠ G x then (1 : ℕ) else 0) +
          (if invFunc F x ≠ (G + lin) x then 1 else 0)) =
        2 * ∑ x : H, if invFunc F x.1 ≠ G x.1 then 1 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x hx ↦ (⟨x, (Finset.mem_filter.mp hx).2⟩ : H))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Subtype.eta x x.2⟩)
        fun x hx ↦ by
          rw [show (G + lin) x = G x by simp [lin, (Finset.mem_filter.mp hx).2], two_mul]
    have hHc : ∑ x ∈ Finset.univ.filter (fun x : F ↦ ¬ absTrace F (a⁻¹ * x) = 0),
        ((if invFunc F x ≠ G x then (1 : ℕ) else 0) +
          (if invFunc F x ≠ (G + lin) x then 1 else 0)) =
        2 ^ (Module.finrank (ZMod 2) F - 1) := by
      have hpt : ∀ x ∈ Finset.univ.filter (fun x : F ↦ ¬ absTrace F (a⁻¹ * x) = 0),
          (if invFunc F x ≠ G x then 1 else 0) +
            (if invFunc F x ≠ (G + lin) x then 1 else 0) = 1 := fun x hx ↦
        (by decide : ∀ z u v : ZMod 2, z ≠ 0 →
          (if u ≠ v then 1 else 0) + (if u ≠ v + z then 1 else 0) = 1)
          (lin x) (invFunc F x) (G x) (Finset.mem_filter.mp hx).2
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_one,
        ← card_filter_absTrace_eq]
      refine Finset.card_bij (fun x _ ↦ a⁻¹ * x)
        (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h ↦ mul_left_cancel₀ (inv_ne_zero ha) h) fun y hy ↦ ⟨a * y,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul, (Finset.mem_filter.mp hy).2]; decide⟩,
          by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]⟩
    omega
  have hp0 := hsum_pair (fun x ↦ g (L x))
    (by simpa only [add_zero] using comp_linearMap_add_mem_rmCodeOver hg L 0)
  have hp1 := hsum_pair (fun x ↦ g (L x + 1)) (comp_linearMap_add_mem_rmCodeOver hg L 1)
  rw [hsum_dist, Finset.sum_add_distrib]; omega

private lemma nonlinearityOrder_deriv_invFunc_ge {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ Module.finrank (ZMod 2) F)
    {a : F} (ha : a ≠ 0) :
    (nonlinearityOrder F ((r : ℤ) - 1) (deriv a (invFunc F)) : ℝ) ≥
      2 * (nonlinearityOrder F ((r : ℤ) - 1) (invFunc F) : ℝ) -
        (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) - 2 := by
  classical
  have _ : CharP F 2 := charP_two_inv (F := F)
  have hfinv : invFunc F = fun x ↦ absTrace F x⁻¹ := funext (invFunc_eq_absTrace_inv hn)
  rw [← nonlinearityOrder_comp_mul_left ((r : ℤ) - 1) (deriv a (invFunc F)) ha]
  obtain ⟨g, hg, hdg⟩ := exists_rmCodeOver_hammingDist_eq (F := F) ((r : ℤ) - 1)
    (fun z ↦ deriv a (invFunc F) (a * z))
  have hagree : ∀ z : F, z ≠ 0 → z ≠ 1 →
      deriv a (invFunc F) (a * z) = invFunc F (a * (z ^ 2 + z)) := fun z hz0 hz1 ↦ by
    have hz1' : z + 1 ≠ 0 := fun h ↦ hz1 (CharTwo.add_eq_zero.mp h)
    rw [deriv_apply, hfinv]
    change absTrace F (a * z)⁻¹ + absTrace F (a * z + a)⁻¹ = absTrace F (a * (z ^ 2 + z))⁻¹
    rw [← absTrace_add, show (a * z)⁻¹ + (a * z + a)⁻¹ = (a * (z ^ 2 + z))⁻¹ by
      rw [show a * z + a = a * (z + 1) by ring, mul_inv, mul_inv, mul_inv, ← mul_add,
        ← one_div z, ← one_div (z + 1), div_add_div 1 1 hz0 hz1', one_mul, mul_one,
        show z + 1 + z = 1 by linear_combination z * (CharTwo.two_eq_zero : (2 : F) = 0),
        show z * (z + 1) = z ^ 2 + z by ring, one_div]]
  have hdist : hammingDist (fun z : F ↦ invFunc F (a * (z ^ 2 + z))) g ≤
      hammingDist (fun z : F ↦ deriv a (invFunc F) (a * z)) g + 2 :=
    (Finset.card_le_card fun z hz ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      by_cases h01 : z = 0 ∨ z = 1
      · exact Or.inr h01
      · push Not at h01; exact Or.inl (by rwa [hagree z h01.1 h01.2])).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _))
  have := hammingDist_invFunc_comp_sq_add_self_ge hr ha hg
  have hreal := Nat.cast_le (α := ℝ).mpr (by omega :
    2 * nonlinearityOrder F ((r : ℤ) - 1) (invFunc F) ≤
      nonlinearityOrder F ((r : ℤ) - 1) (fun z ↦ deriv a (invFunc F) (a * z)) +
        2 ^ (Module.finrank (ZMod 2) F - 1) + 2)
  push_cast at hreal; linarith

/-- Recursive Carlet step for `invFunc` (`Proposition \ref{nlr_lower_bound}`): for `r ≥ 2`, if
$\mathrm{nl}_{r-1}(f_{\mathrm{inv}}) \ge 2^{n-1} - u$, then
$\mathrm{nl}_r(f_{\mathrm{inv}}) \ge 2^{n-1} - \sqrt{(2^n - 1)(u + 1) + 2^{n-2}}$. -/
theorem nonlinearityOrder_invFunc_rec {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℕ} (hr : 2 ≤ r) {u : ℝ}
    (hu : (nonlinearityOrder F ((r : ℤ) - 1) (invFunc F) : ℝ) ≥
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) - u) :
    (nonlinearityOrder F r (invFunc F) : ℝ) ≥
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) -
        Real.sqrt (((2 : ℝ) ^ Module.finrank (ZMod 2) F - 1) * (u + 1) +
          (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 2)) := by
  set n := Module.finrank (ZMod 2) F
  have hn : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · rw [nonlinearityOrder_invFunc_eq_zero_of_finrank_eq_one hn1.symm (by omega), ← hn1] at hu ⊢
    have hs := Real.le_sqrt_of_sq_le (show (1 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ 1 - 1) * (u + 1) +
      (2 : ℝ) ^ (1 - 2) by norm_num at hu ⊢; linarith)
    norm_num at hs ⊢; linarith
  · have hbase := nonlinearityOrder_invFunc_of_deriv_ge (F := F) (r := (r : ℤ)) (by omega)
      (L := (2 : ℝ) ^ (n - 1) - 2 * u - 2) fun a ha ↦ by
        linarith [nonlinearityOrder_deriv_invFunc_ge (F := F) hr hn2 ha]
    have h2n1 : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
      rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
    have hrad : (2 : ℝ) ^ (2 * n) -
        2 * (((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ (n - 1) - 2 * u - 2)) =
        2 ^ 2 * (((2 : ℝ) ^ n - 1) * (u + 1) + (2 : ℝ) ^ (n - 2)) := by
      rw [show (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← pow_add, two_mul],
        two_pow_eq_four_mul hn2, h2n1]; ring
    rw [hrad, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at hbase; linarith

/-- Recursive upper bound sequence `l_r` (`finvBound n r`) for `invFunc`. -/
noncomputable def finvBound (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => Real.sqrt ((2 : ℝ) ^ n - 1 + (2 : ℝ) ^ (n - 2))
  | 2 => Real.sqrt (((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ ((n : ℝ) / 2) + 1) + (2 : ℝ) ^ (n - 2))
  | 3 => (1 / 2 : ℝ) * Real.sqrt (((2 : ℝ) ^ n - 1) *
      Real.sqrt ((2 : ℝ) ^ (3 * (n : ℝ) / 2 + 3) + 3 * (2 : ℝ) ^ (n + 1) -
        (2 : ℝ) ^ ((n : ℝ) / 2 + 3) + 16) + (2 : ℝ) ^ n)
  | r + 1 => Real.sqrt (((2 : ℝ) ^ n - 1) * (finvBound n r + 1) + (2 : ℝ) ^ (n - 2))

/-- Base value `finvBound n 0 = 0`. -/
@[simp] lemma finvBound_zero (n : ℕ) : finvBound n 0 = 0 := by rw [finvBound]
/-- Value `finvBound n 1`. -/
lemma finvBound_one (n : ℕ) :
    finvBound n 1 = Real.sqrt ((2 : ℝ) ^ n - 1 + (2 : ℝ) ^ (n - 2)) := by rw [finvBound]
/-- Value `finvBound n 2`. -/
lemma finvBound_two (n : ℕ) : finvBound n 2 = Real.sqrt (((2 : ℝ) ^ n - 1) *
    ((2 : ℝ) ^ ((n : ℝ) / 2) + 1) + (2 : ℝ) ^ (n - 2)) := by rw [finvBound]
/-- Value `finvBound n 3`. -/
lemma finvBound_three (n : ℕ) : finvBound n 3 = (1 / 2 : ℝ) * Real.sqrt (((2 : ℝ) ^ n - 1) *
    Real.sqrt ((2 : ℝ) ^ (3 * (n : ℝ) / 2 + 3) + 3 * (2 : ℝ) ^ (n + 1) -
      (2 : ℝ) ^ ((n : ℝ) / 2 + 3) + 16) + (2 : ℝ) ^ n) := by rw [finvBound]
/-- Recursive relation `finvBound n (r + 1)` for `r ≥ 3`. -/
lemma finvBound_succ_of_three_le (n : ℕ) {r : ℕ} (hr : 3 ≤ r) : finvBound n (r + 1) =
    Real.sqrt (((2 : ℝ) ^ n - 1) * (finvBound n r + 1) + (2 : ℝ) ^ (n - 2)) := by
  rcases r with _ | _ | _ | k <;> [omega; omega; omega; rfl]
/-- Nonnegativity of `finvBound n r`. -/
lemma finvBound_nonneg (n r : ℕ) : 0 ≤ finvBound n r := by
  rcases r with _ | _ | _ | _ | r <;> [rw [finvBound_zero]; rw [finvBound_one];
    rw [finvBound_two]; rw [finvBound_three]; rw [finvBound_succ_of_three_le n (by omega)]] <;>
    positivity

/-- Recursive lower bound (`Proposition \ref{nlr_lower_bound}`):
$\mathrm{nl}_r(f_{\mathrm{inv}}) \ge 2^{n-1} - \mathrm{finvBound}\;n\;r$ for all `r ≥ 1`. -/
theorem nonlinearityOrder_invFunc_ge_finvBound {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : 1 ≤ r) :
    (nonlinearityOrder F r (invFunc F) : ℝ) ≥
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) - finvBound (Module.finrank (ZMod 2) F) r := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · rw [finvBound_one]; exact nonlinearityOrder_invFunc_r_one_le_bound
  · rcases eq_or_lt_of_le (by omega : 2 ≤ r) with rfl | hr3
    · rw [finvBound_two]; exact nonlinearityOrder_invFunc_r_two_le_bound
    · have hr3' : 3 ≤ r := by omega
      clear hr hr2 hr3
      induction r, hr3' using Nat.le_induction with
      | base => rw [finvBound_three]; exact nonlinearityOrder_invFunc_r_three
      | succ k hk ih =>
        rw [finvBound_succ_of_three_le _ hk]
        exact nonlinearityOrder_invFunc_rec (r := k + 1) (by omega)
          (by simpa [show ((k + 1 : ℕ) : ℤ) - 1 = k by omega] using ih)

end CarletRecursion

/-! ### 4. Closed-form upper bound (`Lemma \ref{l_r_bound}`) and main theorem -/

section MainTheorems

private lemma zpow_neg_succ_two (r : ℕ) :
    (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) := by
  rw [zpow_neg, zpow_neg, Nat.cast_add, Nat.cast_one, zpow_add₀ two_ne_zero, zpow_one, mul_inv]
  ring
private lemma zpow_neg_sub_one_two (r : ℕ) :
    (2 : ℝ) ^ (-(r - 1 : ℤ)) = 2 * (2 : ℝ) ^ (-(r : ℤ)) := by
  rw [show (-(r : ℤ)) = -(r - 1 : ℤ) - 1 by ring, zpow_sub₀ two_ne_zero, zpow_one]; ring

private lemma finvBound_three_le {n : ℕ} (hn : 6 ≤ n) :
    finvBound n 3 ≤
      (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(3 : ℤ))) * (n : ℝ) - (2 : ℝ) ^ (-(3 - 1 : ℤ))) +
        3 * (2 : ℝ) ^ (((1 / 2 : ℝ) - (2 : ℝ) ^ (-(3 : ℤ))) * (n : ℝ)) := by
  rw [finvBound_three]
  set R : ℝ := (2 : ℝ) ^ (3 * (n : ℝ) / 2 + 3) + 3 * (2 : ℝ) ^ (n + 1) -
    (2 : ℝ) ^ ((n : ℝ) / 2 + 3) + 16
  have hn2 : (16 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + 3) :=
    (by norm_num : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ)).trans_le (Real.rpow_le_rpow_of_exponent_le
      (by norm_num) (by linarith [show (6 : ℝ) ≤ n by exact_mod_cast hn]))
  have hinner := (Real.sqrt_le_sqrt (show R ≤ (2 : ℝ) ^ (3 * (n : ℝ) / 2 + 3) +
      3 * (2 : ℝ) ^ ((n : ℝ) + 1) + 0 * (2 : ℝ) ^ (0 : ℝ) by
    dsimp only [R]; rw [← Real.rpow_natCast (2 : ℝ) (n + 1), Nat.cast_add, Nat.cast_one]
    linarith)).trans (sqrt_two_rpow_three_le (by norm_num) le_rfl)
  rw [zero_div, zero_mul, add_zero,
    show (3 * (n : ℝ) / 2 + 3) / 2 = 3 * (n : ℝ) / 4 + 3 / 2 by ring, three_half_mul_two_rpow,
    show (n : ℝ) + 1 - (3 * (n : ℝ) / 4 + 3 / 2) - 1 = (n : ℝ) / 4 - 3 / 2 by ring] at hinner
  have h1 := mul_le_mul (by linarith : (2 : ℝ) ^ n - 1 ≤ (2 : ℝ) ^ n) hinner
    (Real.sqrt_nonneg _) (by positivity)
  rw [mul_add, two_pow_mul_rpow, mul_left_comm ((2 : ℝ) ^ n) 3, two_pow_mul_rpow,
    show (n : ℝ) + (3 * (n : ℝ) / 4 + 3 / 2) = 7 * (n : ℝ) / 4 + 3 / 2 by ring,
    show (n : ℝ) + ((n : ℝ) / 4 - 3 / 2) = 5 * (n : ℝ) / 4 - 3 / 2 by ring] at h1
  have hs := (Real.sqrt_le_sqrt (by rw [Real.rpow_natCast]; linarith :
    ((2 : ℝ) ^ n - 1) * Real.sqrt R + (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (7 * (n : ℝ) / 4 + 3 / 2) +
      3 * (2 : ℝ) ^ (5 * (n : ℝ) / 4 - 3 / 2) + 1 * (2 : ℝ) ^ (n : ℝ))).trans
    (sqrt_two_rpow_three_le (by norm_num) (by norm_num))
  rw [show (7 * (n : ℝ) / 4 + 3 / 2) / 2 = 7 * (n : ℝ) / 8 + 3 / 4 by ring,
    three_half_mul_two_rpow, half_mul_two_rpow,
    show 5 * (n : ℝ) / 4 - 3 / 2 - (7 * (n : ℝ) / 8 + 3 / 4) - 1 =
      3 * (n : ℝ) / 8 - 13 / 4 by ring,
    show (n : ℝ) - (7 * (n : ℝ) / 8 + 3 / 4) - 1 = (n : ℝ) / 8 - 7 / 4 by ring] at hs
  have ht1 := two_rpow_le_mul (a := 3 * (n : ℝ) / 8 - 13 / 4)
    (b := ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(3 : ℤ))) * (n : ℝ)) (c := -3) (by norm_num; linarith)
  have ht2 := two_rpow_le_mul (a := (n : ℝ) / 8 - 7 / 4)
    (b := ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(3 : ℤ))) * (n : ℝ)) (c := -1)
    (by norm_num; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg _])
  have hlead := half_mul_two_rpow (7 * (n : ℝ) / 8 + 3 / 4)
  rw [show 7 * (n : ℝ) / 8 + 3 / 4 - 1 =
    (1 - (2 : ℝ) ^ (-(3 : ℤ))) * (n : ℝ) - (2 : ℝ) ^ (-(3 - 1 : ℤ)) by norm_num; ring] at hlead
  norm_num at ht1 ht2
  linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (((1 / 2 : ℝ) - (2 : ℝ) ^ (-(3 : ℤ))) * (n : ℝ)) by
    positivity]

/-- Closed-form upper bound on `finvBound n r` (`Lemma \ref{l_r_bound}`): for `3 ≤ r` with
`r + 3 ≤ n`, $\mathrm{finvBound}\;n\;r \le 2^{(1 - 2^{-r})n - 2^{-(r-1)}} +
3 \cdot 2^{(\frac{1}{2} - 2^{-r})n}$. -/
theorem finvBound_le {n r : ℕ} (hr : 3 ≤ r) (hn : r + 3 ≤ n) :
    finvBound n r ≤
      (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(r : ℤ))) * (n : ℝ) - (2 : ℝ) ^ (-(r - 1 : ℤ))) +
        3 * (2 : ℝ) ^ (((1 / 2 : ℝ) - (2 : ℝ) ^ (-(r : ℤ))) * (n : ℝ)) := by
  induction r, hr using Nat.le_induction with
  | base => exact finvBound_three_le hn
  | succ r hr3 ih =>
    rw [finvBound_succ_of_three_le n hr3]
    set A : ℝ := (1 - (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) * (n : ℝ) -
      (2 : ℝ) ^ (-(((r + 1 : ℕ) : ℤ) - 1))
    set E : ℝ := ((1 / 2 : ℝ) - (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) * (n : ℝ)
    have hsub1 : (((r + 1 : ℕ) : ℤ) - 1) = (r : ℤ) := by omega
    have hz_prev := zpow_neg_sub_one_two r; have hz_r1 := zpow_neg_succ_two r
    have hmul := mul_le_mul (by linarith : (2 : ℝ) ^ n - 1 ≤ (2 : ℝ) ^ n)
      (add_le_add_right (ih (by omega)) 1) (by linarith [finvBound_nonneg n r]) (by positivity)
    rw [mul_add ((2 : ℝ) ^ n), mul_add ((2 : ℝ) ^ n), mul_one, two_pow_mul_rpow,
      mul_left_comm ((2 : ℝ) ^ n) 3, two_pow_mul_rpow,
      show (n : ℝ) + ((1 - (2 : ℝ) ^ (-(r : ℤ))) * (n : ℝ) - (2 : ℝ) ^ (-(r - 1 : ℤ))) =
        (2 - (2 : ℝ) ^ (-(r : ℤ))) * (n : ℝ) - (2 : ℝ) ^ (-(r - 1 : ℤ)) by ring,
      show (n : ℝ) + ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(r : ℤ))) * (n : ℝ) =
        ((3 / 2 : ℝ) - (2 : ℝ) ^ (-(r : ℤ))) * (n : ℝ) by ring] at hmul
    have hs := (Real.sqrt_le_sqrt (by
      rw [Real.rpow_natCast]; linarith [two_pow_eq_four_mul (by omega : 2 ≤ n)] :
      ((2 : ℝ) ^ n - 1) * (finvBound n r + 1) + (2 : ℝ) ^ (n - 2) ≤
        (2 : ℝ) ^ ((2 - (2 : ℝ) ^ (-(r : ℤ))) * (n : ℝ) - (2 : ℝ) ^ (-(r - 1 : ℤ))) +
          3 * (2 : ℝ) ^ (((3 / 2 : ℝ) - (2 : ℝ) ^ (-(r : ℤ))) * (n : ℝ)) +
          (5 / 4 : ℝ) * (2 : ℝ) ^ (n : ℝ))).trans
      (sqrt_two_rpow_three_le (by norm_num) (by norm_num))
    rw [show ((2 - (2 : ℝ) ^ (-(r : ℤ))) * (n : ℝ) - (2 : ℝ) ^ (-(r - 1 : ℤ))) / 2 = A by
          dsimp only [A]; rw [hsub1, hz_prev, hz_r1]; ring,
      three_half_mul_two_rpow,
      show ((3 / 2 : ℝ) - (2 : ℝ) ^ (-(r : ℤ))) * (n : ℝ) - A - 1 =
        E - 1 + (2 : ℝ) ^ (-(r : ℤ)) by dsimp only [A, E]; rw [hsub1, hz_r1]; ring,
      show ((5 / 4 : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) - A) =
          5 * (2 : ℝ) ^ ((2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) * (n : ℝ) - 3 + (2 : ℝ) ^ (-(r : ℤ))) by
        rw [show (5 / 4 : ℝ) / 2 = 5 * (2 : ℝ) ^ (-3 : ℝ) by norm_num, mul_assoc,
          ← Real.rpow_add two_pos]; congr 2; dsimp only [A]; rw [hsub1, hz_r1]; ring] at hs
    have hr_le : (2 : ℝ) ^ (-(r : ℤ)) ≤ 1 / 8 := by
      rw [zpow_neg, zpow_natCast, inv_le_iff_one_le_mul₀ (by positivity)]
      have : (8 : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.pow_le_pow_right two_pos hr3
      linarith
    have hhalf : (2 : ℝ) ^ (-1 / 2 : ℝ) ≤ 3 / 4 := by
      nlinarith [two_rpow_neg_half_sq, show (0 : ℝ) ≤ (2 : ℝ) ^ (-1 / 2 : ℝ) by positivity]
    have ht1 := (two_rpow_le_mul (a := E - 1 + (2 : ℝ) ^ (-(r : ℤ))) (b := E) (c := -1 / 2)
      (by linarith)).trans (mul_le_mul_of_nonneg_right hhalf (by positivity))
    have ht2 := two_rpow_le_mul
      (a := (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) * (n : ℝ) - 3 + (2 : ℝ) ^ (-(r : ℤ)))
      (b := E) (c := -5) (by
        dsimp only [E]; rw [hz_r1]
        nlinarith [show (7 : ℝ) ≤ n by exact_mod_cast (by omega : 7 ≤ n)])
    rw [show (2 : ℝ) ^ (-5 : ℝ) = 1 / 32 by norm_num] at ht2
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ E by positivity]

/-- Main higher-order nonlinearity lower bound for the inverse function
(`Theorem \ref{finv_nlr_lowerbound}` / `Theorem \ref{thm:inverse_lb}`): for `r = 1 ∨ 3 ≤ r`,
$\mathrm{nl}_r(f_{\mathrm{inv}}) \ge 2^{n-1} - 2^{(1 - 2^{-r})n - 2^{-(r-1)}} - 3 \cdot 2^{n/2}$
(with tighter `r = 1` bound in `nonlinearityOrder_invFunc_r_one`, and Carlet's sharp `r = 2`
bound $2^{n-1} - 2^{3n/4} - \frac{1}{2} 2^{n/4}$ in `nonlinearityOrder_invFunc_r_two`). -/
theorem nonlinearityOrder_invFunc_ge {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℕ} (hr : r = 1 ∨ 3 ≤ r) :
    (nonlinearityOrder F r (invFunc F) : ℝ) ≥
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) -
        (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(r : ℤ))) * (Module.finrank (ZMod 2) F : ℝ) -
          (2 : ℝ) ^ (-(r - 1 : ℤ))) -
        3 * (2 : ℝ) ^ ((Module.finrank (ZMod 2) F : ℝ) / 2) := by
  set n := Module.finrank (ZMod 2) F
  have hn : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
  have hpos_half : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  rcases hr with rfl | hr3
  · have h1 := nonlinearityOrder_invFunc_r_one (F := F)
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    rw [show (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-((1 : ℕ) : ℤ))) * (n : ℝ) -
        (2 : ℝ) ^ (-(((1 : ℕ) : ℤ) - 1))) = (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) by
      rw [half_mul_two_rpow]; congr 1; norm_num; ring]; linarith
  · by_cases hnr : r + 3 ≤ n
    · have hfb := nonlinearityOrder_invFunc_ge_finvBound (F := F) (by omega : 1 ≤ r)
      have hle := finvBound_le hr3 hnr
      have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by
        have : (0 : ℝ) ≤ (2 : ℝ) ^ (-(r : ℤ)) := by positivity
        nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg _] :
        ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(r : ℤ))) * (n : ℝ) ≤ (n : ℝ) / 2)
      linarith
    · have hpow_r : ∀ m : ℕ, 3 ≤ m → m + 4 ≤ 2 ^ m := fun m hm ↦ Nat.le_induction
        (by norm_num) (fun k hk ih ↦ by
          have := Nat.pow_le_pow_right two_pos hk; rw [pow_succ]; omega) m hm
      have h2r : ((n : ℝ) + 2) * (2 : ℝ) ^ (-(r : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_one (by positivity)]
        exact_mod_cast (by omega : n + 2 ≤ r + 4).trans (hpow_r r hr3)
      have hpow_le := (Real.rpow_natCast (2 : ℝ) (n - 1)).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show ((n - 1 : ℕ) : ℝ) ≤
            (1 - (2 : ℝ) ^ (-(r : ℤ))) * (n : ℝ) - (2 : ℝ) ^ (-(r - 1 : ℤ)) by
          rw [Nat.cast_sub hn, Nat.cast_one, zpow_neg_sub_one_two]; linarith))
      linarith [Nat.cast_nonneg (α := ℝ) (nonlinearityOrder F r (invFunc F))]

end MainTheorems

end Papers.arxiv_2309_11229
