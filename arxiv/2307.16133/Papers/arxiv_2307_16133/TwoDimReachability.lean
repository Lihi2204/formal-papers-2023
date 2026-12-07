module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingwen Wang, Ying Jiang, Shiguang Feng,
   Lvzhou Li, "Universal approach to deterministic spatial search via alternating quantum
   walks", arXiv:2307.16133v4, https://arxiv.org/abs/2307.16133. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16133.KroneckerReduction

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# 2D Unitary Reachability for Singular-Overlap Quantum Search

* Exact 2-step `|⟨w₀|e₁⟩| = 1/√2` phase-shift preparation
  (`two_step_inv_sqrt_two_of_phase`) when `W e₁ = e₁`,
  `W e₂ = e^{-i α} e₂`, `α ∈ [π/4, 3π/4]`.
* Uniform `O(1)`-step 2D unitary reachability (`twoDim_reach_of_unitary_bounded`) when `W` has
  two distinct eigenphases and `0 < ε ≤ |⟨w₀|W|w₀⟩| ≤ 1 - ε`.
-/

public section

open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open Cslib.Quantum SimpleGraph

namespace Papers.arxiv_2307_16133

/-! ### 3. Exact 2-Step `1 / √2` Phase Preparation (Form A) -/

section TwoStepPhase

/-- **Exact 2-step `|⟨w₀|e₁⟩| = 1/√2` preparation (Form A)**:
For orthonormal `e₁, e₂`, `w₀ = (1/√2)(e₁ + e₂)`, and `W` acting as `W e₁ = e₁`,
`W e₂ = e^{-i α} e₂`, `π/4 ≤ α ≤ 3π/4`, there exist `(γ, θ : Fin 2 → ℝ)` such that
`e₁ = e^{-i γ} (∏_{k=0}^1 phaseOp w₀ (θ k) * W) w₀`. -/
theorem two_step_inv_sqrt_two_of_phase {V : Type*} [Fintype V] [DecidableEq V]
    {e₁ e₂ w₀ : EuclideanSpace ℂ V}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℂ = 0)
    (hw₀ : w₀ = ((Real.sqrt 2)⁻¹ : ℂ) • e₁ + ((Real.sqrt 2)⁻¹ : ℂ) • e₂)
    {W : Matrix V V ℂ} {α : ℝ}
    (hWe₁ : Matrix.toEuclideanLin W e₁ = e₁)
    (hWe₂ : Matrix.toEuclideanLin W e₂ = Complex.exp (-Complex.I * (α : ℂ)) • e₂)
    (hα_lo : Real.pi / 4 ≤ α) (hα_hi : α ≤ 3 * Real.pi / 4) :
    ∃ (γ : ℝ) (θ : Fin 2 → ℝ),
      e₁ = Complex.exp (-Complex.I * (γ : ℂ)) •
        Matrix.toEuclideanLin (finProd fun k : Fin 2 ↦ phaseOp w₀ (θ k) * W) w₀ := by
  have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₁]; norm_num
  have he₂₂ : ⟪e₂, e₂⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₂]; norm_num
  have he₂₁ : ⟪e₂, e₁⟫_ℂ = 0 := by rw [← inner_conj_symm, horth]; simp
  set z : ℂ := Complex.exp (-Complex.I * (α : ℂ))
  have hz_re : z.re = Real.cos α := by
    dsimp only [z]
    rw [show -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hz_im : z.im = -Real.sin α := by
    dsimp only [z]
    rw [show -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hz_norm : z.re ^ 2 + z.im ^ 2 = 1 := by
    rw [hz_re, hz_im, neg_sq]; exact Real.cos_sq_add_sin_sq α
  have hzz : starRingEnd ℂ z * z = 1 := by
    rw [Complex.conj_mul']
    have h1 : Complex.normSq z = 1 := by rw [Complex.normSq_apply]; nlinarith
    norm_cast
    rw [Complex.sq_norm, h1]
  have hsin_sq_ge : (1 / 2 : ℝ) ≤ (Real.sin α) ^ 2 := by
    have hsin_ge : (Real.sqrt 2)⁻¹ ≤ Real.sin α := by
      have hsq_sin : Real.sin (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
        rw [Real.sin_pi_div_four]
        have h2 : Real.sqrt 2 ≠ 0 := by positivity
        field_simp; rw [Real.sq_sqrt (by norm_num)]
      rw [← hsq_sin]
      rcases le_total α (Real.pi / 2) with h | h
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hα_lo
      · rw [← Real.sin_pi_sub α]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    nlinarith [show (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ by positivity,
      show ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  have hq_nonneg : 0 ≤ (Real.cos α) ^ 2 / (Real.sin α) ^ 2 := by positivity
  have hq_le_one : (Real.cos α) ^ 2 / (Real.sin α) ^ 2 ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith [Real.cos_sq_add_sin_sq α]
  set q : ℝ := (Real.cos α) ^ 2 / (Real.sin α) ^ 2
  set θ₁ : ℝ := Real.arccos q
  set c₁ : ℂ := Complex.exp (-Complex.I * (θ₁ : ℂ))
  have hc₁_re : c₁.re = q := by
    dsimp only [c₁]
    rw [show -Complex.I * (θ₁ : ℂ) = ((-θ₁ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    exact Real.cos_arccos (by linarith) hq_le_one
  have hc₁_norm : c₁.re ^ 2 + c₁.im ^ 2 = 1 := by
    have h := Complex.norm_exp_ofReal_mul_I (-θ₁)
    rw [show ((-θ₁ : ℝ) : ℂ) * Complex.I = -Complex.I * (θ₁ : ℂ) by
      push_cast; ring] at h
    have hsq : c₁.re ^ 2 + c₁.im ^ 2 = ‖c₁‖ ^ 2 := by
      simp only [c₁, Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hsq, h, one_pow]
  have hcc : starRingEnd ℂ c₁ * c₁ = 1 := by
    rw [Complex.conj_mul']
    have h1 : Complex.normSq c₁ = 1 := by rw [Complex.normSq_apply]; nlinarith
    norm_cast
    rw [Complex.sq_norm, h1]
  set u₁ : ℂ := (1 - z) / 2 + c₁ * ((1 + z) / 2)
  set u₂ : ℂ := -(1 - z) / 2 + c₁ * ((1 + z) / 2)
  have hu₁_eq : 1 - (1 - c₁) * ((1 + z) / 2) = u₁ := by simp only [u₁]; ring
  have hu₂_eq : z - (1 - c₁) * ((1 + z) / 2) = u₂ := by simp only [u₂]; ring
  have hre_zero : (starRingEnd ℂ u₁ * (z * u₂)).re = 0 := by
    have hz_minus : z * (1 - starRingEnd ℂ z) = z - 1 := by
      calc z * (1 - starRingEnd ℂ z) = z - starRingEnd ℂ z * z := by ring
        _ = z - 1 := by rw [hzz]
    have hz_plus : z * (1 + starRingEnd ℂ z) = z + 1 := by
      calc z * (1 + starRingEnd ℂ z) = z + starRingEnd ℂ z * z := by ring
        _ = z + 1 := by rw [hzz]
    have hprod_id : starRingEnd ℂ u₁ * (z * u₂) =
        (1 + z ^ 2) / 2 + ((c₁ + starRingEnd ℂ c₁) / 2) * ((z ^ 2 - 1) / 2) := by
      dsimp only [u₁, u₂]
      simp only [map_add, map_sub, map_div₀, map_mul, map_one, map_ofNat]
      calc ((1 - starRingEnd ℂ z) / 2 + starRingEnd ℂ c₁ * ((1 + starRingEnd ℂ z) / 2)) *
            (z * (-(1 - z) / 2 + c₁ * ((1 + z) / 2)))
          = (-(z * (1 - starRingEnd ℂ z)) * (1 - z) +
              c₁ * (z * (1 - starRingEnd ℂ z)) * (1 + z) -
              starRingEnd ℂ c₁ * (z * (1 + starRingEnd ℂ z)) * (1 - z) +
              (starRingEnd ℂ c₁ * c₁) * (z * (1 + starRingEnd ℂ z)) * (1 + z)) / 4 := by ring
        _ = (-(z - 1) * (1 - z) + c₁ * (z - 1) * (1 + z) -
              starRingEnd ℂ c₁ * (z + 1) * (1 - z) + 1 * (z + 1) * (1 + z)) / 4 := by
              rw [hz_minus, hz_plus, hcc]
        _ = (1 + z ^ 2) / 2 + ((c₁ + starRingEnd ℂ c₁) / 2) * ((z ^ 2 - 1) / 2) := by ring
    have hc_re_eq : (c₁ + starRingEnd ℂ c₁) / 2 = (c₁.re : ℂ) := by
      rw [Complex.add_conj]; push_cast; ring
    rw [hprod_id, hc_re_eq]
    have hre1 : ((1 + z ^ 2) / 2).re = (1 + (z.re ^ 2 - z.im ^ 2)) / 2 := by
      simp [sq, Complex.mul_re]
    have hre2 : ((c₁.re : ℂ) * ((z ^ 2 - 1) / 2)).re =
        c₁.re * ((z.re ^ 2 - z.im ^ 2 - 1) / 2) := by
      simp [sq, Complex.mul_re]
    rw [Complex.add_re, hre1, hre2, hz_re, hz_im, hc₁_re, neg_sq]
    have hcs := Real.cos_sq_add_sin_sq α
    have h1eq : (1 + (Real.cos α ^ 2 - Real.sin α ^ 2)) / 2 = Real.cos α ^ 2 := by linarith
    have h2eq : (Real.cos α ^ 2 - Real.sin α ^ 2 - 1) / 2 = -Real.sin α ^ 2 := by linarith
    rw [h1eq, h2eq]
    have hsin_nz : Real.sin α ^ 2 ≠ 0 := by linarith
    dsimp only [q]
    rw [mul_neg, div_mul_cancel₀ _ hsin_nz, add_neg_cancel]
  have hu_sq_sum : starRingEnd ℂ u₁ * u₁ + starRingEnd ℂ u₂ * u₂ = 2 := by
    dsimp only [u₁, u₂]
    simp only [map_add, map_sub, map_neg, map_div₀, map_mul, map_one, map_ofNat]
    calc ((1 - starRingEnd ℂ z) / 2 + starRingEnd ℂ c₁ * ((1 + starRingEnd ℂ z) / 2)) *
            ((1 - z) / 2 + c₁ * ((1 + z) / 2)) +
          (-(1 - starRingEnd ℂ z) / 2 + starRingEnd ℂ c₁ * ((1 + starRingEnd ℂ z) / 2)) *
            (-(1 - z) / 2 + c₁ * ((1 + z) / 2))
        = ((1 - starRingEnd ℂ z) * (1 - z) +
            (starRingEnd ℂ c₁ * c₁) * ((1 + starRingEnd ℂ z) * (1 + z))) / 2 := by ring
      _ = ((1 - starRingEnd ℂ z - z + starRingEnd ℂ z * z) +
            1 * (1 + starRingEnd ℂ z + z + starRingEnd ℂ z * z)) / 2 := by rw [hcc]; ring
      _ = 2 := by rw [hzz]; ring
  have hnorm_sum : (Complex.normSq (u₁ + z * u₂) : ℝ) = 2 := by
    have hc : (Complex.normSq (u₁ + z * u₂) : ℂ) = (2 : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]
      have hconj_eq : starRingEnd ℂ (starRingEnd ℂ u₁ * (z * u₂)) =
          starRingEnd ℂ (z * u₂) * u₁ := by
        simp [mul_comm]
      have hre_c : starRingEnd ℂ u₁ * (z * u₂) + starRingEnd ℂ (z * u₂) * u₁ = 0 := by
        rw [← hconj_eq, Complex.add_conj, hre_zero]; simp
      calc starRingEnd ℂ (u₁ + z * u₂) * (u₁ + z * u₂)
          = starRingEnd ℂ u₁ * u₁ + (starRingEnd ℂ z * z) * (starRingEnd ℂ u₂ * u₂) +
              (starRingEnd ℂ u₁ * (z * u₂) + starRingEnd ℂ (z * u₂) * u₁) := by
              simp only [map_add, map_mul]; ring
        _ = starRingEnd ℂ u₁ * u₁ + starRingEnd ℂ u₂ * u₂ + 0 := by
              rw [hzz, one_mul, hre_c]
        _ = 2 := by rw [add_zero, hu_sq_sum]
    exact Complex.ofReal_injective hc
  have hnorm_diff : (Complex.normSq (u₁ - z * u₂) : ℝ) = 2 := by
    have hpoly : Complex.normSq (u₁ - z * u₂) =
        Complex.normSq (u₁ + z * u₂) - 4 * (starRingEnd ℂ u₁ * (z * u₂)).re := by
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [hpoly, hnorm_sum, hre_zero]; ring
  have hnorm_eq : ‖u₁ + z * u₂‖ = ‖u₁ - z * u₂‖ := by
    have hs1 : ‖u₁ + z * u₂‖ ^ 2 = 2 := by rw [Complex.sq_norm]; exact hnorm_sum
    have hs2 : ‖u₁ - z * u₂‖ ^ 2 = 2 := by rw [Complex.sq_norm]; exact hnorm_diff
    nlinarith only [hs1, hs2, norm_nonneg (u₁ + z * u₂), norm_nonneg (u₁ - z * u₂)]
  have hsum_ne : u₁ + z * u₂ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hnorm_sum; norm_num at hnorm_sum
  obtain ⟨φ₂, hφ₂⟩ := exists_phase_between_of_norm_eq hsum_ne hnorm_eq
  set θ₂ : ℝ := -φ₂
  have hc₂ : Complex.exp (-Complex.I * (θ₂ : ℂ)) * (u₁ + z * u₂) = u₁ - z * u₂ := by
    rw [show -Complex.I * (θ₂ : ℂ) = Complex.I * (φ₂ : ℂ) by
      simp only [θ₂]; push_cast; ring]
    exact hφ₂.symm
  set r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hr2 : r ^ 2 = (2 : ℂ)⁻¹ := by
    simp only [r, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hstep1 :
      Matrix.toEuclideanLin (phaseOp w₀ θ₁ * W) w₀ =
        (r * u₁) • e₁ + (r * u₂) • e₂ := by
    have hWw₀ : Matrix.toEuclideanLin W w₀ = r • e₁ + (r * z) • e₂ := by
      rw [hw₀, map_add, map_smul, map_smul, hWe₁, hWe₂, smul_smul]
    have hinn : ⟪w₀, Matrix.toEuclideanLin W w₀⟫_ℂ = (1 + z) / 2 := by
      rw [hWw₀, hw₀]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        he₁₁, he₂₂, horth, he₂₁, mul_one, mul_zero, add_zero, zero_add]
      have hconj : starRingEnd ℂ r = r := by simp only [r, map_inv₀, Complex.conj_ofReal]
      rw [hconj]
      calc r * r + r * z * r = (r ^ 2) * (1 + z) := by ring
        _ = (1 + z) / 2 := by rw [hr2]; ring
    rw [toEuclideanLin_mul_apply, toEuclideanLin_phaseOp, hinn, hWw₀, hw₀]
    ext i
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [← hu₁_eq, ← hu₂_eq]
    ring
  have hstep2 : Matrix.toEuclideanLin (W * phaseOp w₀ θ₁ * W) w₀ =
      (r * u₁) • e₁ + (r * (z * u₂)) • e₂ := by
    rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, hstep1, map_add, map_smul, map_smul, hWe₁,
      hWe₂, smul_smul]
    congr 2; ring
  have hstep3 : Matrix.toEuclideanLin (phaseOp w₀ θ₂ * W * phaseOp w₀ θ₁ * W) w₀ =
      (r * (u₁ - z * u₂)) • e₁ := by
    have hinn2 : ⟪w₀, Matrix.toEuclideanLin (W * phaseOp w₀ θ₁ * W) w₀⟫_ℂ =
        (u₁ + z * u₂) / 2 := by
      rw [hstep2, hw₀]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        he₁₁, he₂₂, horth, he₂₁, mul_one, mul_zero, add_zero, zero_add]
      have hconj : starRingEnd ℂ r = r := by simp only [r, map_inv₀, Complex.conj_ofReal]
      rw [hconj]
      calc r * u₁ * r + r * (z * u₂) * r = (r ^ 2) * (u₁ + z * u₂) := by ring
        _ = (u₁ + z * u₂) / 2 := by rw [hr2]; ring
    rw [Matrix.mul_assoc, Matrix.mul_assoc, toEuclideanLin_mul_apply, toEuclideanLin_phaseOp,
      ← Matrix.mul_assoc, hinn2, hstep2, hw₀]
    ext i
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hlhs : r * u₁ * e₁.ofLp i + r * (z * u₂) * e₂.ofLp i -
        (1 - Complex.exp (-Complex.I * (θ₂ : ℂ))) * ((u₁ + z * u₂) / 2) *
          (r * e₁.ofLp i + r * e₂.ofLp i) =
        (r / 2) * (u₁ - z * u₂ + Complex.exp (-Complex.I * (θ₂ : ℂ)) * (u₁ + z * u₂)) *
          e₁.ofLp i +
        (r / 2) *
          (-(u₁ - z * u₂) + Complex.exp (-Complex.I * (θ₂ : ℂ)) * (u₁ + z * u₂)) *
          e₂.ofLp i := by ring
    rw [hlhs, hc₂]
    ring
  have hcoeff_norm : ‖r * (u₁ - z * u₂)‖ = 1 := by
    have hdiff_norm : ‖u₁ - z * u₂‖ = Real.sqrt 2 := by
      have hsq : ‖u₁ - z * u₂‖ ^ 2 = 2 := by rw [Complex.sq_norm]; exact hnorm_diff
      have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith only [hsq, h2sq, norm_nonneg (u₁ - z * u₂), Real.sqrt_nonneg 2]
    have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hr_norm : ‖r‖ = (Real.sqrt 2)⁻¹ := by
      simp only [r, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2pos]
    rw [norm_mul, hr_norm, hdiff_norm, inv_mul_cancel₀ h2pos.ne']
  obtain ⟨γ, hγ⟩ :=
    @exists_phase_between_of_norm_eq 1 (r * (u₁ - z * u₂)) one_ne_zero
      (by rw [norm_one, hcoeff_norm])
  refine ⟨γ, ![θ₂, θ₁], ?_⟩
  have hprod : finProd (fun k : Fin 2 ↦ phaseOp w₀ (![θ₂, θ₁] k) * W) =
      phaseOp w₀ θ₂ * W * phaseOp w₀ θ₁ * W := by
    rw [finProd_succ, finProd_one]
    simp [Matrix.mul_assoc]
  rw [hprod, hstep3, smul_smul]
  have hcancel : Complex.exp (-Complex.I * (γ : ℂ)) * (r * (u₁ - z * u₂)) = 1 := by
    rw [hγ, mul_one, ← Complex.exp_add,
      show -Complex.I * (γ : ℂ) + Complex.I * (γ : ℂ) = 0 by ring, Complex.exp_zero]
  rw [hcancel, one_smul]

end TwoStepPhase

/-! ### 4. Uniform `O(1)`-Step 2D Unitary Reachability (Form B) -/

section BoundedTwoDimReach

/-- Helper: single step of the 2D unitary angle recursion on
`span{e₁, e₂} = span{w₀, w₀⊥}`. -/
private lemma twoDim_angle_step {V : Type*} [Fintype V] [DecidableEq V]
    {e₁ e₂ w₀ w₀p : EuclideanSpace ℂ V}
    (_ : ‖e₁‖ = 1) (_ : ‖e₂‖ = 1) (_ : ⟪e₁, e₂⟫_ℂ = 0)
    (hw₀_norm : ‖w₀‖ = 1) (hw₀p_norm : ‖w₀p‖ = 1)
    (hw₀_orth : ⟪w₀, w₀p⟫_ℂ = 0)
    {W : Matrix V V ℂ} (hW : Wᴴ * W = 1) (_ : W * Wᴴ = 1)
    (hW_span : ∀ v, v ∈ Submodule.span ℂ ({w₀, w₀p} : Set (EuclideanSpace ℂ V)) →
      Matrix.toEuclideanLin W v ∈ Submodule.span ℂ ({w₀, w₀p} : Set (EuclideanSpace ℂ V)))
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < Real.pi / 2)
    (hα_eq : ‖⟪w₀, Matrix.toEuclideanLin W w₀⟫_ℂ‖ = Real.cos α)
    {x y : ℂ} {φ φ' : ℝ}
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ Real.pi / 2)
    (hx : ‖x‖ = Real.cos φ) (hy : ‖y‖ = Real.sin φ)
    (hφ'0 : 0 ≤ φ') (hφ'1 : φ' ≤ Real.pi / 2)
    (hlo : |φ - α| ≤ φ')
    (hhi : φ' ≤ min (φ + α) (Real.pi - (φ + α))) :
    ∃ (θ : ℝ) (x' y' : ℂ),
      ‖x'‖ = Real.cos φ' ∧ ‖y'‖ = Real.sin φ' ∧
      Matrix.toEuclideanLin (W * phaseOp w₀ θ) (x • w₀ + y • w₀p) =
        x' • w₀ + y' • w₀p := by
  have hw1 : ⟪w₀, w₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hw₀_norm]; norm_num
  have hwp1 : ⟪w₀p, w₀p⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hw₀p_norm]; norm_num
  have hwp0 : ⟪w₀p, w₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hw₀_orth]; simp
  set c : ℂ := ⟪w₀, Matrix.toEuclideanLin W w₀⟫_ℂ
  set c₂ : ℂ := ⟪w₀p, Matrix.toEuclideanLin W w₀⟫_ℂ
  set d : ℂ := ⟪w₀, Matrix.toEuclideanLin W w₀p⟫_ℂ
  set d₂ : ℂ := ⟪w₀p, Matrix.toEuclideanLin W w₀p⟫_ℂ
  have hspan_basis : ∀ v ∈ Submodule.span ℂ ({w₀, w₀p} : Set (EuclideanSpace ℂ V)),
      v = ⟪w₀, v⟫_ℂ • w₀ + ⟪w₀p, v⟫_ℂ • w₀p := by
    intro v hv
    rw [Submodule.mem_span_pair] at hv
    obtain ⟨a, b, rfl⟩ := hv
    simp only [inner_add_right, inner_smul_right, hw1, hw₀_orth, hwp0, hwp1, mul_one, mul_zero,
      add_zero, zero_add]
  have hWw₀_eq : Matrix.toEuclideanLin W w₀ = c • w₀ + c₂ • w₀p :=
    hspan_basis _ (hW_span w₀ (Submodule.subset_span (Set.mem_insert _ _)))
  have hWwp_eq : Matrix.toEuclideanLin W w₀p = d • w₀ + d₂ • w₀p :=
    hspan_basis _ (hW_span w₀p (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hc_sq : ‖c‖ ^ 2 + ‖c₂‖ ^ 2 = 1 := by
    have h1 : ‖Matrix.toEuclideanLin W w₀‖ ^ 2 = 1 := by
      rw [norm_toEuclideanLin_of_unitary hW, hw₀_norm, one_pow]
    have h2 : ⟪Matrix.toEuclideanLin W w₀, Matrix.toEuclideanLin W w₀⟫_ℂ =
        starRingEnd ℂ c * c + starRingEnd ℂ c₂ * c₂ := by
      conv_lhs => rw [hWw₀_eq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hw1, hwp1,
        hw₀_orth, hwp0, mul_one, mul_zero, add_zero, zero_add]
      ring
    rw [inner_self_eq_norm_sq_to_K, Complex.conj_mul', Complex.conj_mul'] at h2
    have h2' : ((‖Matrix.toEuclideanLin W w₀‖ ^ 2 : ℝ) : ℂ) =
        ((‖c‖ ^ 2 + ‖c₂‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; exact h2
    rw [← Complex.ofReal_injective h2', h1]
  have hd_sq : ‖d‖ ^ 2 + ‖d₂‖ ^ 2 = 1 := by
    have h1 : ‖Matrix.toEuclideanLin W w₀p‖ ^ 2 = 1 := by
      rw [norm_toEuclideanLin_of_unitary hW, hw₀p_norm, one_pow]
    have h2 : ⟪Matrix.toEuclideanLin W w₀p, Matrix.toEuclideanLin W w₀p⟫_ℂ =
        starRingEnd ℂ d * d + starRingEnd ℂ d₂ * d₂ := by
      conv_lhs => rw [hWwp_eq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hw1, hwp1,
        hw₀_orth, hwp0, mul_one, mul_zero, add_zero, zero_add]
      ring
    rw [inner_self_eq_norm_sq_to_K, Complex.conj_mul', Complex.conj_mul'] at h2
    have h2' : ((‖Matrix.toEuclideanLin W w₀p‖ ^ 2 : ℝ) : ℂ) =
        ((‖d‖ ^ 2 + ‖d₂‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; exact h2
    rw [← Complex.ofReal_injective h2', h1]
  have hcd_orth : starRingEnd ℂ c * d + starRingEnd ℂ c₂ * d₂ = 0 := by
    have h1 : ⟪Matrix.toEuclideanLin W w₀, Matrix.toEuclideanLin W w₀p⟫_ℂ = 0 := by
      rw [inner_toEuclideanLin_of_unitary hW, hw₀_orth]
    conv_lhs at h1 => rw [hWw₀_eq, hWwp_eq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hw1, hwp1,
      hw₀_orth, hwp0, mul_one, mul_zero, add_zero, zero_add] at h1
    linear_combination h1
  have hprod_eq : ‖c‖ ^ 2 * ‖d‖ ^ 2 = ‖c₂‖ ^ 2 * ‖d₂‖ ^ 2 := by
    have heq : starRingEnd ℂ c * d = -(starRingEnd ℂ c₂ * d₂) :=
      eq_neg_of_add_eq_zero_left hcd_orth
    have hn := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) heq
    simpa [norm_neg, norm_mul, RCLike.norm_conj, mul_pow] using hn
  have hcd_sum : ‖c‖ ^ 2 + ‖d‖ ^ 2 = 1 := by
    nlinarith only [hc_sq, hd_sq, hprod_eq]
  have hd_norm : ‖d‖ = Real.sin α := by
    have hsq : ‖d‖ ^ 2 = Real.sin α ^ 2 := by
      have hsc := Real.cos_sq_add_sin_sq α
      rw [← show ‖c‖ = Real.cos α from hα_eq] at hsc
      linarith only [hcd_sum, hsc]
    have hsin_nn : 0 ≤ Real.sin α :=
      Real.sin_nonneg_of_nonneg_of_le_pi hα0.le (by linarith only [hα1, Real.pi_pos])
    nlinarith only [hsq, norm_nonneg d, hsin_nn]
  have hsin_α_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith only [hα1, Real.pi_pos])
  set z₁ : ℂ := c * x
  set z₂ : ℂ := d * y
  have hz₁ : ‖z₁‖ = Real.cos α * Real.cos φ := by rw [norm_mul, hα_eq, hx]
  have hz₂ : ‖z₂‖ = Real.sin α * Real.sin φ := by rw [norm_mul, hd_norm, hy]
  let α₁ : ℝ := Complex.arg z₁
  let α₂ : ℝ := Complex.arg z₂
  have hz₁_pol : z₁ = (‖z₁‖ : ℂ) * Complex.exp (Complex.I * (α₁ : ℂ)) :=
    eq_norm_mul_exp_I_arg z₁
  have hz₂_pol : z₂ = (‖z₂‖ : ℂ) * Complex.exp (Complex.I * (α₂ : ℂ)) :=
    eq_norm_mul_exp_I_arg z₂
  let f : ℝ → ℝ := fun θ ↦ ‖Complex.exp (-Complex.I * (θ : ℂ)) * z₁ + z₂‖
  have hf_cont : Continuous f := by
    change Continuous fun θ : ℝ ↦ ‖Complex.exp (-Complex.I * (θ : ℂ)) * z₁ + z₂‖
    fun_prop
  set θ₀ : ℝ := α₁ - α₂ + Real.pi
  set θ₁ : ℝ := α₁ - α₂
  have hθ_le : θ₁ ≤ θ₀ := by linarith [Real.pi_pos]
  have hf₀ : f θ₀ = |Real.cos (φ + α)| := by
    change ‖Complex.exp (-Complex.I * (θ₀ : ℂ)) * z₁ + z₂‖ = |Real.cos (φ + α)|
    conv_lhs => rw [hz₁_pol, hz₂_pol]
    have hmul : Complex.exp (-Complex.I * ((α₁ - α₂ + Real.pi : ℝ) : ℂ)) *
        ((‖z₁‖ : ℂ) * Complex.exp (Complex.I * (α₁ : ℂ))) =
        -(‖z₁‖ : ℂ) * Complex.exp (Complex.I * (α₂ : ℂ)) := by
      have hexp : Complex.exp (-Complex.I * ((α₁ - α₂ + Real.pi : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (α₁ : ℂ)) = -Complex.exp (Complex.I * (α₂ : ℂ)) := by
        rw [← Complex.exp_add]
        have harg :
            -Complex.I * ((α₁ - α₂ + Real.pi : ℝ) : ℂ) + Complex.I * (α₁ : ℂ) =
              Complex.I * (α₂ : ℂ) + -((Real.pi : ℂ) * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
      calc Complex.exp (-Complex.I * ((α₁ - α₂ + Real.pi : ℝ) : ℂ)) *
              ((‖z₁‖ : ℂ) * Complex.exp (Complex.I * (α₁ : ℂ)))
          = (‖z₁‖ : ℂ) *
              (Complex.exp (-Complex.I * ((α₁ - α₂ + Real.pi : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (α₁ : ℂ))) := by ring
        _ = -(‖z₁‖ : ℂ) * Complex.exp (Complex.I * (α₂ : ℂ)) := by rw [hexp]; ring
    have hdiff_cast :
        -(‖z₁‖ : ℂ) + (‖z₂‖ : ℂ) = ((‖z₂‖ - ‖z₁‖ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hmul, ← add_mul, hdiff_cast, norm_mul,
      show Complex.I * (α₂ : ℂ) = (α₂ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hz₁, hz₂]
    have hsub : Real.sin α * Real.sin φ - Real.cos α * Real.cos φ = -Real.cos (φ + α) := by
      rw [Real.cos_add]; ring
    rw [hsub, abs_neg]
  have hf₁ : f θ₁ = Real.cos (φ - α) := by
    change ‖Complex.exp (-Complex.I * (θ₁ : ℂ)) * z₁ + z₂‖ = Real.cos (φ - α)
    conv_lhs => rw [hz₁_pol, hz₂_pol]
    have hmul : Complex.exp (-Complex.I * ((α₁ - α₂ : ℝ) : ℂ)) *
        ((‖z₁‖ : ℂ) * Complex.exp (Complex.I * (α₁ : ℂ))) =
        (‖z₁‖ : ℂ) * Complex.exp (Complex.I * (α₂ : ℂ)) := by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hmul, ← add_mul, ← Complex.ofReal_add, norm_mul,
      show Complex.I * (α₂ : ℂ) = (α₂ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), hz₁, hz₂, Real.cos_sub]
    ring
  have hcos_le_hi : Real.cos φ' ≤ f θ₁ := by
    rw [hf₁, ← Real.cos_abs (φ - α)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hlo
  have hcos_ge_lo : f θ₀ ≤ Real.cos φ' := by
    rw [hf₀]
    have hcos_min : Real.cos (min (φ + α) (Real.pi - (φ + α))) = |Real.cos (φ + α)| := by
      rcases le_total (φ + α) (Real.pi / 2) with h | h
      · rw [min_eq_left (by linarith),
          abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h⟩)]
      · rw [min_eq_right (by linarith), Real.cos_pi_sub,
          abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith))]
    rw [← hcos_min]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hφ'0
      ((min_le_left _ _).trans (by linarith)) hhi
  obtain ⟨θ, _, hθ_eq⟩ := intermediate_value_Icc' hθ_le hf_cont.continuousOn
    ⟨hcos_ge_lo, hcos_le_hi⟩
  have hphase_act : Matrix.toEuclideanLin (phaseOp w₀ θ) (x • w₀ + y • w₀p) =
      (Complex.exp (-Complex.I * (θ : ℂ)) * x) • w₀ + y • w₀p := by
    rw [map_add, map_smul, map_smul, toEuclideanLin_phaseOp_self hw₀_norm,
      toEuclideanLin_phaseOp_of_inner_eq_zero hw₀_orth, smul_smul, mul_comm x _]
  have hW_res : Matrix.toEuclideanLin (W * phaseOp w₀ θ) (x • w₀ + y • w₀p) ∈
      Submodule.span ℂ ({w₀, w₀p} : Set (EuclideanSpace ℂ V)) := by
    rw [toEuclideanLin_mul_apply, hphase_act]
    refine hW_span _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_insert _ _))) (Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_insert_of_mem _ rfl))))
  set x' : ℂ :=
    ⟪w₀, Matrix.toEuclideanLin (W * phaseOp w₀ θ) (x • w₀ + y • w₀p)⟫_ℂ
  set y' : ℂ :=
    ⟪w₀p, Matrix.toEuclideanLin (W * phaseOp w₀ θ) (x • w₀ + y • w₀p)⟫_ℂ
  have hx'_eq : x' = Complex.exp (-Complex.I * (θ : ℂ)) * z₁ + z₂ := by
    dsimp only [x']
    rw [toEuclideanLin_mul_apply, hphase_act, map_add, map_smul, map_smul,
      inner_add_right, inner_smul_right, inner_smul_right]
    dsimp only [z₁, z₂, c, d]
    ring
  have hx'_norm : ‖x'‖ = Real.cos φ' := by rw [hx'_eq]; exact hθ_eq
  have hy'_norm : ‖y'‖ = Real.sin φ' := by
    have hunit_op : (W * phaseOp w₀ θ)ᴴ * (W * phaseOp w₀ θ) = 1 := by
      rw [Matrix.conjTranspose_mul]
      calc (phaseOp w₀ θ)ᴴ * Wᴴ * (W * phaseOp w₀ θ)
          = (phaseOp w₀ θ)ᴴ * (Wᴴ * W) * phaseOp w₀ θ := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hW, Matrix.mul_one, phaseOp_conjTranspose_mul hw₀_norm]
    have hnorm_in : ‖x • w₀ + y • w₀p‖ ^ 2 = 1 := by
      have h1 : ⟪x • w₀ + y • w₀p, x • w₀ + y • w₀p⟫_ℂ =
          starRingEnd ℂ x * x + starRingEnd ℂ y * y := by
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hw1, hwp1,
          hw₀_orth, hwp0, mul_one, mul_zero, add_zero, zero_add]
        ring
      rw [inner_self_eq_norm_sq_to_K, Complex.conj_mul', Complex.conj_mul'] at h1
      have h1' :
          ((‖x • w₀ + y • w₀p‖ ^ 2 : ℝ) : ℂ) =
            ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; exact h1
      rw [Complex.ofReal_injective h1', hx, hy, Real.cos_sq_add_sin_sq]
    have hnorm_out : ‖x' • w₀ + y' • w₀p‖ ^ 2 = 1 := by
      rw [← hspan_basis _ hW_res, norm_toEuclideanLin_of_unitary hunit_op, hnorm_in]
    have hnorm_sum : ‖x'‖ ^ 2 + ‖y'‖ ^ 2 = 1 := by
      have h1 : ⟪x' • w₀ + y' • w₀p, x' • w₀ + y' • w₀p⟫_ℂ =
          starRingEnd ℂ x' * x' + starRingEnd ℂ y' * y' := by
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hw1, hwp1,
          hw₀_orth, hwp0, mul_one, mul_zero, add_zero, zero_add]
        ring
      rw [inner_self_eq_norm_sq_to_K, Complex.conj_mul', Complex.conj_mul'] at h1
      have h1' :
          ((‖x' • w₀ + y' • w₀p‖ ^ 2 : ℝ) : ℂ) =
            ((‖x'‖ ^ 2 + ‖y'‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; exact h1
      rw [← Complex.ofReal_injective h1', hnorm_out]
    rw [hx'_norm] at hnorm_sum
    have hsc' := Real.cos_sq_add_sin_sq φ'
    have hsq : ‖y'‖ ^ 2 = Real.sin φ' ^ 2 := by linarith only [hnorm_sum, hsc']
    have hsin_nonneg : 0 ≤ Real.sin φ' :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ'0 (by linarith only [hφ'1, Real.pi_pos])
    nlinarith only [hsq, norm_nonneg y', hsin_nonneg]
  exact ⟨θ, x', y', hx'_norm, hy'_norm, hspan_basis _ hW_res⟩

/-- Helper: chain `k` steps of `twoDim_angle_step` starting from `W w₀` into `finProd`. -/
private lemma twoDim_angle_chain {V : Type*} [Fintype V] [DecidableEq V]
    {e₁ e₂ w₀ w₀p : EuclideanSpace ℂ V}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℂ = 0)
    (hw₀_norm : ‖w₀‖ = 1) (hw₀p_norm : ‖w₀p‖ = 1)
    (hw₀_orth : ⟪w₀, w₀p⟫_ℂ = 0)
    {W : Matrix V V ℂ} (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1)
    (hW_span : ∀ v, v ∈ Submodule.span ℂ ({w₀, w₀p} : Set (EuclideanSpace ℂ V)) →
      Matrix.toEuclideanLin W v ∈ Submodule.span ℂ ({w₀, w₀p} : Set (EuclideanSpace ℂ V)))
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < Real.pi / 2)
    (hα_eq : ‖⟪w₀, Matrix.toEuclideanLin W w₀⟫_ℂ‖ = Real.cos α)
    {k : ℕ} (φ : ℕ → ℝ) (hφ₀ : φ 0 = α)
    (hφ_mem : ∀ j ≤ k, 0 ≤ φ j ∧ φ j ≤ Real.pi / 2)
    (hφ_step : ∀ j < k,
      |φ j - α| ≤ φ (j + 1) ∧ φ (j + 1) ≤ min (φ j + α) (Real.pi - (φ j + α))) :
    ∃ (θ : Fin k → ℝ) (x y : ℂ),
      ‖x‖ = Real.cos (φ k) ∧ ‖y‖ = Real.sin (φ k) ∧
      Matrix.toEuclideanLin (finProd fun j : Fin k ↦ W * phaseOp w₀ (θ j))
        (Matrix.toEuclideanLin W w₀) = x • w₀ + y • w₀p := by
  have hw1 : ⟪w₀, w₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hw₀_norm]; norm_num
  have hwp1 : ⟪w₀p, w₀p⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hw₀p_norm]; norm_num
  have hwp0 : ⟪w₀p, w₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hw₀_orth]; simp
  have hspan_basis : ∀ v ∈ Submodule.span ℂ ({w₀, w₀p} : Set (EuclideanSpace ℂ V)),
      v = ⟪w₀, v⟫_ℂ • w₀ + ⟪w₀p, v⟫_ℂ • w₀p := by
    intro v hv
    rw [Submodule.mem_span_pair] at hv
    obtain ⟨a, b, rfl⟩ := hv
    simp only [inner_add_right, inner_smul_right, hw1, hw₀_orth, hwp0, hwp1, mul_one, mul_zero,
      add_zero, zero_add]
  induction k with
  | zero =>
    have hWw₀_mem := hW_span w₀ (Submodule.subset_span (Set.mem_insert _ _))
    set x₀ : ℂ := ⟪w₀, Matrix.toEuclideanLin W w₀⟫_ℂ
    set y₀ : ℂ := ⟪w₀p, Matrix.toEuclideanLin W w₀⟫_ℂ
    have hx₀ : ‖x₀‖ = Real.cos (φ 0) := by rw [hφ₀]; exact hα_eq
    have hy₀ : ‖y₀‖ = Real.sin (φ 0) := by
      have hnorm : ‖x₀ • w₀ + y₀ • w₀p‖ ^ 2 = 1 := by
        rw [← hspan_basis _ hWw₀_mem, norm_toEuclideanLin_of_unitary hW, hw₀_norm, one_pow]
      have h1 : ⟪x₀ • w₀ + y₀ • w₀p, x₀ • w₀ + y₀ • w₀p⟫_ℂ =
          starRingEnd ℂ x₀ * x₀ + starRingEnd ℂ y₀ * y₀ := by
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hw1, hwp1,
          hw₀_orth, hwp0, mul_one, mul_zero, add_zero, zero_add]
        ring
      rw [inner_self_eq_norm_sq_to_K, Complex.conj_mul', Complex.conj_mul'] at h1
      have h1' :
          ((‖x₀ • w₀ + y₀ • w₀p‖ ^ 2 : ℝ) : ℂ) =
            ((‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; exact h1
      have hsum : ‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 = 1 := by
        rw [← Complex.ofReal_injective h1', hnorm]
      rw [hx₀] at hsum
      have hsc0 := Real.cos_sq_add_sin_sq (φ 0)
      have hsq : ‖y₀‖ ^ 2 = Real.sin (φ 0) ^ 2 := by linarith only [hsum, hsc0]
      have hsin_nonneg : 0 ≤ Real.sin (φ 0) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (hφ_mem 0 le_rfl).1
          (by linarith only [(hφ_mem 0 le_rfl).2, Real.pi_pos])
      nlinarith only [hsq, norm_nonneg y₀, hsin_nonneg]
    exact ⟨Fin.elim0, x₀, y₀, hx₀, hy₀,
      by rw [finProd_zero, toEuclideanLin_one_apply]; exact hspan_basis _ hWw₀_mem⟩
  | succ k ih =>
    obtain ⟨θ_prev, x₁, y₁, hx₁, hy₁, hψ₁⟩ := ih
      (fun j hj ↦ hφ_mem j (Nat.le_succ_of_le hj))
      (fun j hj ↦ hφ_step j (Nat.lt_succ_of_lt hj))
    obtain ⟨θ_last, x₂, y₂, hx₂, hy₂, hψ₂⟩ :=
      twoDim_angle_step he₁ he₂ horth hw₀_norm
        hw₀p_norm hw₀_orth hW hW' hW_span α hα0 hα1 hα_eq (hφ_mem k (Nat.le_succ k)).1
        (hφ_mem k (Nat.le_succ k)).2 hx₁ hy₁ (hφ_mem (k + 1) le_rfl).1
        (hφ_mem (k + 1) le_rfl).2 (hφ_step k (Nat.lt_succ_self k)).1
        (hφ_step k (Nat.lt_succ_self k)).2
    refine ⟨Fin.cons θ_last θ_prev, x₂, y₂, hx₂, hy₂, ?_⟩
    rw [finProd_succ, Fin.cons_zero]
    have htail :
        (fun j : Fin k ↦ W * phaseOp w₀ (@Fin.cons k (fun _ ↦ ℝ) θ_last θ_prev j.succ)) =
        fun j : Fin k ↦ W * phaseOp w₀ (θ_prev j) := by
      funext j; simp
    rw [htail, toEuclideanLin_mul_apply, hψ₁, hψ₂]

/-- Re-bracketing `phaseOp w₀ θ_last * (∏ W * phaseOp w₀ (θ j)) * W` into
`∏ phaseOp w₀ (θ' j) * W`. -/
private lemma phase_walk_rebracket {V : Type*} [Fintype V] [DecidableEq V]
    (w₀ : EuclideanSpace ℂ V) (W : Matrix V V ℂ) {k : ℕ}
    (θ_last : ℝ) (θ : Fin k → ℝ) :
    phaseOp w₀ θ_last * (finProd fun j : Fin k ↦ W * phaseOp w₀ (θ j)) * W =
      finProd fun j : Fin (k + 1) ↦
        phaseOp w₀ (@Fin.cons k (fun _ ↦ ℝ) θ_last θ j) * W := by
  induction k generalizing θ_last with
  | zero =>
    simp [finProd_zero, finProd_one]
  | succ k ih =>
    rw [finProd_succ]
    have h1 := ih (θ 0) (fun j ↦ θ j.succ)
    have hcons : (fun j : Fin (k + 1) ↦
        phaseOp w₀ (@Fin.cons k (fun _ ↦ ℝ) (θ 0) (fun j ↦ θ j.succ) j) * W) =
        (fun j : Fin (k + 1) ↦ phaseOp w₀ (θ j) * W) := by
      funext j
      refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
    rw [hcons] at h1
    have hcons' : (fun j : Fin (k + 1) ↦
        phaseOp w₀ (@Fin.cons (k + 1) (fun _ ↦ ℝ) θ_last θ j.succ) * W) =
        (fun j : Fin (k + 1) ↦ phaseOp w₀ (θ j) * W) := by
      funext j; simp
    calc phaseOp w₀ θ_last *
          (W * phaseOp w₀ (θ 0) * finProd (fun j ↦ W * phaseOp w₀ (θ j.succ))) * W
        = (phaseOp w₀ θ_last * W) *
            (phaseOp w₀ (θ 0) * finProd (fun j ↦ W * phaseOp w₀ (θ j.succ)) * W) := by
            simp only [Matrix.mul_assoc]
      _ = (phaseOp w₀ θ_last * W) *
            finProd (fun j : Fin (k + 1) ↦ phaseOp w₀ (θ j) * W) := by
            rw [h1]
      _ = finProd (fun j : Fin (k + 1 + 1) ↦
            phaseOp w₀ (@Fin.cons (k + 1) (fun _ ↦ ℝ) θ_last θ j) * W) := by
            conv_rhs => rw [finProd_succ, Fin.cons_zero, hcons']

private def chain3 (a b c : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | _ => c

private lemma chain3_zero (a b c : ℝ) : chain3 a b c 0 = a := rfl
private lemma chain3_one (a b c : ℝ) : chain3 a b c 1 = b := rfl
private lemma chain3_two (a b c : ℝ) : chain3 a b c 2 = c := rfl
private lemma chain3_one_add_one (a b c : ℝ) : chain3 a b c (1 + 1) = c := rfl

private lemma chain3_reach {a b c bd : ℝ} (hbd : (2 : ℝ) ≤ bd)
    (ha : 0 ≤ a ∧ a ≤ Real.pi / 2)
    (hb : 0 ≤ b ∧ b ≤ Real.pi / 2)
    (hc : 0 ≤ c ∧ c ≤ Real.pi / 2)
    (h01 : b ≤ min (a + a) (Real.pi - (a + a)))
    (h12 : |b - a| ≤ c ∧ c ≤ min (b + a) (Real.pi - (b + a))) :
    ∃ k : ℕ, (k : ℝ) ≤ bd ∧
      ∃ φ : ℕ → ℝ, φ 0 = a ∧ φ k = c ∧
        (∀ j ≤ k, 0 ≤ φ j ∧ φ j ≤ Real.pi / 2) ∧
        (∀ j < k, |φ j - a| ≤ φ (j + 1) ∧
          φ (j + 1) ≤ min (φ j + a) (Real.pi - (φ j + a))) := by
  refine ⟨2, by norm_num; exact hbd, chain3 a b c, rfl, rfl, ?_, ?_⟩
  · intro j hj
    interval_cases j <;> simp only [chain3_zero, chain3_one, chain3_two]
    · exact ha
    · exact hb
    · exact hc
  · intro j hj
    interval_cases j <;> simp only [chain3_zero, chain3_one, chain3_one_add_one]
    · rw [sub_self, abs_zero]
      exact ⟨hb.1, h01⟩
    · exact h12

/-- Helper: constructive 4-regime angle schedule reaching any `φ_t ∈ [0, π/2]` from
`α ∈ (0, π/2)` in `k ≤ Nat.ceil (Real.pi / (2 * min α (Real.pi / 2 - α))) + 2` steps. -/
private lemma exists_reach_chain (α φ_t : ℝ) (hα0 : 0 < α) (hα1 : α < Real.pi / 2)
    (hφ0 : 0 ≤ φ_t) (hφ1 : φ_t ≤ Real.pi / 2) :
    ∃ k : ℕ,
      (k : ℝ) ≤ Real.pi / (2 * min α (Real.pi / 2 - α)) + 2 ∧
      ∃ φ : ℕ → ℝ, φ 0 = α ∧ φ k = φ_t ∧
        (∀ j ≤ k, 0 ≤ φ j ∧ φ j ≤ Real.pi / 2) ∧
        (∀ j < k, |φ j - α| ≤ φ (j + 1) ∧
          φ (j + 1) ≤ min (φ j + α) (Real.pi - (φ j + α))) := by
  set m_gap : ℝ := min α (Real.pi / 2 - α)
  have hm_pos : 0 < m_gap := lt_min hα0 (by linarith)
  have hm_le_a : m_gap ≤ α := min_le_left _ _
  have hm_le_e : m_gap ≤ Real.pi / 2 - α := min_le_right _ _
  have hpi_ge_a : Real.pi / (2 * α) ≤ Real.pi / (2 * m_gap) :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  set η : ℝ := Real.pi / 2 - α
  have hη_eq : η = Real.pi / 2 - α := rfl
  have hη_pos : 0 < η := by linarith
  have hpi_ge_e : Real.pi / (2 * η) ≤ Real.pi / (2 * m_gap) :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have h0_gap : (0 : ℝ) ≤ Real.pi / (2 * m_gap) := by positivity
  by_cases hα_lo : α ≤ Real.pi / 4
  · by_cases h1 : φ_t ≤ 2 * α
    · refine ⟨1, ?_, fun j ↦ if j = 0 then α else φ_t, rfl, by simp, ?_, ?_⟩
      · push_cast; linarith
      · intro j hj; interval_cases j <;> simp <;> constructor <;> linarith
      · intro j hj
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
        simp only [Nat.zero_add, ↓reduceIte, Nat.one_ne_zero, sub_self, abs_zero]
        exact ⟨hφ0, le_min (by linarith) (by linarith)⟩
    · push Not at h1
      by_cases h2 : φ_t ≤ η
      · set r : ℕ := Nat.floor (φ_t / α) - 1
        have hr_ge : 1 ≤ r := by
          have h2le : 2 ≤ Nat.floor (φ_t / α) := Nat.le_floor (by
            rw [le_div_iff₀ hα0]; norm_num; linarith)
          omega
        have hr_le : ((r + 1 : ℕ) : ℝ) * α ≤ φ_t := by
          have hfl : (Nat.floor (φ_t / α) : ℝ) ≤ φ_t / α := Nat.floor_le (by positivity)
          have hcast : ((r + 1 : ℕ) : ℝ) = (Nat.floor (φ_t / α) : ℝ) := by
            exact_mod_cast (by omega : r + 1 = Nat.floor (φ_t / α))
          rw [hcast]; exact (le_div_iff₀ hα0).mp hfl
        have hr_lt : φ_t < ((r + 2 : ℕ) : ℝ) * α := by
          have hfl : φ_t / α < (Nat.floor (φ_t / α) : ℝ) + 1 := Nat.lt_floor_add_one _
          have hcast : ((r + 2 : ℕ) : ℝ) = (Nat.floor (φ_t / α) : ℝ) + 1 := by
            exact_mod_cast (by omega : r + 2 = Nat.floor (φ_t / α) + 1)
          rw [hcast]; exact (div_lt_iff₀ hα0).mp hfl
        let φ : ℕ → ℝ := fun j ↦ if j ≤ r then ((j + 1 : ℕ) : ℝ) * α else φ_t
        refine ⟨r + 1, ?_, φ, by simp [φ], by simp [φ], ?_, ?_⟩
        · have hbd : ((r + 1 : ℕ) : ℝ) ≤ Real.pi / (2 * α) := by
            calc ((r + 1 : ℕ) : ℝ) ≤ φ_t / α := (le_div_iff₀ hα0).mpr hr_le
              _ ≤ (Real.pi / 2) / α := div_le_div_of_nonneg_right hφ1 hα0.le
              _ = Real.pi / (2 * α) := by ring
          linarith
        · intro j hj
          by_cases hjr : j ≤ r
          · simp only [φ, hjr, ↓reduceIte]
            have hle : ((j + 1 : ℕ) : ℝ) * α ≤ ((r + 1 : ℕ) : ℝ) * α :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hjr) hα0.le
            exact ⟨by positivity, by linarith⟩
          · simp only [φ, hjr, ↓reduceIte]; exact ⟨hφ0, hφ1⟩
        · intro j hj
          by_cases hjr : j < r
          · have hj1 : j ≤ r := hjr.le; have hj2 : j + 1 ≤ r := hjr
            simp only [φ, hj1, hj2, ↓reduceIte]
            have hdiff : ((j + 1 : ℕ) : ℝ) * α - α = ((j : ℕ) : ℝ) * α := by
              push_cast; ring
            have hsum : ((j + 1 : ℕ) : ℝ) * α + α = ((j + 1 + 1 : ℕ) : ℝ) * α := by
              push_cast; ring
            have h0j : ((j : ℕ) : ℝ) * α ≤ ((j + 1 + 1 : ℕ) : ℝ) * α :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ j + 1 + 1)) hα0.le
            have hle_r : ((j + 1 + 1 : ℕ) : ℝ) * α ≤ ((r + 1 : ℕ) : ℝ) * α :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j + 2 ≤ r + 1)) hα0.le
            rw [hdiff, abs_of_nonneg (by positivity), hsum]
            exact ⟨h0j, le_min le_rfl (by linarith)⟩
          · have hjeq : j = r := by omega
            subst hjeq
            simp only [φ, le_rfl, ↓reduceIte, show ¬ (r + 1 ≤ r) by omega]
            have hr_diff : ((r + 1 : ℕ) : ℝ) * α - α = ((r : ℕ) : ℝ) * α := by
              push_cast; ring
            have hr_step : ((r : ℕ) : ℝ) * α ≤ ((r + 1 : ℕ) : ℝ) * α :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r ≤ r + 1)) hα0.le
            have hsum : ((r + 1 : ℕ) : ℝ) * α + α = ((r + 2 : ℕ) : ℝ) * α := by
              push_cast; ring
            rw [hr_diff, abs_of_nonneg (by positivity), hsum]
            exact ⟨by linarith, le_min (by linarith) (by linarith [hη_eq])⟩
      · push Not at h2
        by_cases hη_lo : η ≤ 2 * α
        · exact chain3_reach (by linarith)
            ⟨hα0.le, hα1.le⟩ ⟨hη_pos.le, by linarith⟩ ⟨hφ0, hφ1⟩
            (le_min (by linarith) (by linarith))
            ⟨by rw [abs_le]; constructor <;> linarith,
              le_min (by linarith) (by linarith)⟩
        · push Not at hη_lo
          set r : ℕ := Nat.floor (η / α) - 1
          have hr_ge : 1 ≤ r := by
            have h2le : 2 ≤ Nat.floor (η / α) :=
              Nat.le_floor (by rw [le_div_iff₀ hα0]; norm_num; linarith)
            omega
          have hr_le : ((r + 1 : ℕ) : ℝ) * α ≤ η := by
            have hfl : (Nat.floor (η / α) : ℝ) ≤ η / α := Nat.floor_le (by positivity)
            have hcast : ((r + 1 : ℕ) : ℝ) = (Nat.floor (η / α) : ℝ) := by
              exact_mod_cast (by omega : r + 1 = Nat.floor (η / α))
            rw [hcast]; exact (le_div_iff₀ hα0).mp hfl
          have hr_lt : η < ((r + 2 : ℕ) : ℝ) * α := by
            have hfl : η / α < (Nat.floor (η / α) : ℝ) + 1 := Nat.lt_floor_add_one _
            have hcast : ((r + 2 : ℕ) : ℝ) = (Nat.floor (η / α) : ℝ) + 1 := by
              exact_mod_cast (by omega : r + 2 = Nat.floor (η / α) + 1)
            rw [hcast]; exact (div_lt_iff₀ hα0).mp hfl
          let φ : ℕ → ℝ := fun j ↦
            if j ≤ r then ((j + 1 : ℕ) : ℝ) * α else if j = r + 1 then η else φ_t
          refine ⟨r + 2, ?_, φ, by simp [φ], by simp [φ], ?_, ?_⟩
          · have hbd : ((r + 1 : ℕ) : ℝ) ≤ Real.pi / (2 * α) := by
              calc ((r + 1 : ℕ) : ℝ) ≤ η / α := (le_div_iff₀ hα0).mpr hr_le
                _ ≤ (Real.pi / 2) / α := div_le_div_of_nonneg_right (by linarith) hα0.le
                _ = Real.pi / (2 * α) := by ring
            have hcast : ((r + 2 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
            linarith
          · intro j _
            by_cases hjr : j ≤ r
            · simp only [φ, hjr, ↓reduceIte]
              have hle : ((j + 1 : ℕ) : ℝ) * α ≤ ((r + 1 : ℕ) : ℝ) * α :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hjr) hα0.le
              exact ⟨by positivity, by linarith⟩
            · by_cases hj1 : j = r + 1
              · subst hj1
                simp only [φ, show ¬ (r + 1 ≤ r) by omega, ↓reduceIte]
                exact ⟨hη_pos.le, by linarith [hη_eq]⟩
              · simp only [φ, hjr, hj1, ↓reduceIte]; exact ⟨hφ0, hφ1⟩
          · intro j hj
            by_cases hjr : j < r
            · have hj1 : j ≤ r := hjr.le; have hj2 : j + 1 ≤ r := hjr
              simp only [φ, hj1, hj2, ↓reduceIte]
              have hdiff : ((j + 1 : ℕ) : ℝ) * α - α = ((j : ℕ) : ℝ) * α := by
                push_cast; ring
              have hsum : ((j + 1 : ℕ) : ℝ) * α + α = ((j + 1 + 1 : ℕ) : ℝ) * α := by
                push_cast; ring
              have h0j : ((j : ℕ) : ℝ) * α ≤ ((j + 1 + 1 : ℕ) : ℝ) * α :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ j + 1 + 1)) hα0.le
              have hle_r : ((j + 1 + 1 : ℕ) : ℝ) * α ≤ ((r + 1 : ℕ) : ℝ) * α :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j + 2 ≤ r + 1)) hα0.le
              rw [hdiff, abs_of_nonneg (by positivity), hsum]
              exact ⟨h0j, le_min le_rfl (by linarith [hη_eq])⟩
            · by_cases hjeq : j = r
              · subst hjeq
                simp only [φ, le_rfl, ↓reduceIte, show ¬ (r + 1 ≤ r) by omega]
                have hr_diff : ((r + 1 : ℕ) : ℝ) * α - α = ((r : ℕ) : ℝ) * α := by
                  push_cast; ring
                have hr_step : ((r : ℕ) : ℝ) * α ≤ ((r + 1 : ℕ) : ℝ) * α :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r ≤ r + 1)) hα0.le
                have hsum : ((r + 1 : ℕ) : ℝ) * α + α = ((r + 2 : ℕ) : ℝ) * α := by
                  push_cast; ring
                rw [hr_diff, abs_of_nonneg (by positivity), hsum]
                exact ⟨by linarith, le_min (by linarith) (by linarith [hη_eq])⟩
              · have hj1 : j = r + 1 := by omega
                subst hj1
                simp only [φ, show ¬ (r + 1 ≤ r) by omega, show ¬ (r + 2 ≤ r) by omega,
                  ↓reduceIte, show r + 2 ≠ r + 1 by omega]
                exact ⟨by rw [abs_le]; constructor <;> linarith [hη_eq],
                  le_min (by linarith [hη_eq]) (by linarith [hη_eq])⟩
  · push Not at hα_lo
    by_cases h1 : φ_t ≤ 2 * η
    · refine ⟨1, ?_, fun j ↦ if j = 0 then α else φ_t, rfl, by simp, ?_, ?_⟩
      · push_cast; linarith
      · intro j hj; interval_cases j <;> simp <;> constructor <;> linarith
      · intro j hj
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
        simp only [Nat.zero_add, ↓reduceIte, Nat.one_ne_zero, sub_self, abs_zero]
        exact ⟨hφ0, le_min (by linarith [hη_eq]) (by linarith [hη_eq])⟩
    · push Not at h1
      by_cases hα_38 : α ≤ 3 * Real.pi / 8
      · exact chain3_reach (by linarith)
          ⟨hα0.le, hα1.le⟩ ⟨hη_pos.le, by linarith⟩ ⟨hφ0, hφ1⟩
          (le_min (by linarith) (by linarith))
          ⟨by rw [abs_le]; constructor <;> linarith,
            le_min (by linarith) (by linarith)⟩
      · push Not at hα_38
        by_cases hα_25 : α < 2 * Real.pi / 5
        · by_cases hφ_a : φ_t ≤ α
          · exact chain3_reach (b := 2 * η) (by linarith)
              ⟨hα0.le, hα1.le⟩ ⟨by linarith, by linarith⟩ ⟨hφ0, hφ1⟩
              (le_min (by linarith) (by linarith))
              ⟨by rw [abs_le]; constructor <;> linarith,
                le_min (by linarith) (by linarith)⟩
          · push Not at hφ_a
            exact chain3_reach (by linarith)
              ⟨hα0.le, hα1.le⟩ ⟨hη_pos.le, by linarith⟩ ⟨hφ0, hφ1⟩
              (le_min (by linarith) (by linarith))
              ⟨by rw [abs_le]; constructor <;> linarith,
                le_min (by linarith) (by linarith)⟩
        · push Not at hα_25
          by_cases hφ_a : α < φ_t
          · exact chain3_reach (by linarith)
              ⟨hα0.le, hα1.le⟩ ⟨hη_pos.le, by linarith⟩ ⟨hφ0, hφ1⟩
              (le_min (by linarith) (by linarith))
              ⟨by rw [abs_le]; constructor <;> linarith,
                le_min (by linarith) (by linarith)⟩
          · push Not at hφ_a
            have h4η_le : 4 * η ≤ α := by linarith [hη_eq]
            have hsum_id : α + η = Real.pi / 2 := by linarith [hη_eq]
            set r : ℕ := Nat.floor (α / (4 * η))
            have hr_le : (r : ℝ) * (4 * η) ≤ α :=
              (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
            have h4r : 4 * (r : ℝ) * η ≤ α := by linarith
            have hr_lt : α < ((r : ℝ) + 1) * (4 * η) :=
              (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
            have hr_bd : ((2 * r + 2 : ℕ) : ℝ) ≤ Real.pi / (2 * m_gap) + 2 := by
              have h1' : 2 * (r : ℝ) ≤ α / (2 * η) := by
                rw [le_div_iff₀ (by positivity)]; linarith
              have h2' : α / (2 * η) ≤ Real.pi / (2 * η) :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
              push_cast; linarith
            by_cases hmid : φ_t < 2 * ((r : ℝ) + 1) * η
            · set j₀ : ℕ := Nat.floor (φ_t / (2 * η))
              have hj₀_le_r : j₀ ≤ r := by
                have hfl : (j₀ : ℝ) ≤ φ_t / (2 * η) := Nat.floor_le (by positivity)
                have hlt : (j₀ : ℝ) < (r : ℝ) + 1 := by
                  calc (j₀ : ℝ) ≤ φ_t / (2 * η) := hfl
                    _ < (2 * ((r : ℝ) + 1) * η) / (2 * η) :=
                        div_lt_div_of_pos_right hmid (by positivity)
                    _ = (r : ℝ) + 1 := by field_simp
                have hnat : j₀ < r + 1 := by exact_mod_cast hlt
                omega
              have hj₀_le : 2 * (j₀ : ℝ) * η ≤ φ_t := by
                have := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity) :
                  (j₀ : ℝ) ≤ φ_t / (2 * η))
                linarith
              have hj₀_lt : φ_t < 2 * ((j₀ : ℝ) + 1) * η := by
                have := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one (φ_t / (2 * η)))
                linarith
              have h2j0_r : 2 * (j₀ : ℝ) * η ≤ 2 * (r : ℝ) * η :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (by exact_mod_cast hj₀_le_r) (by norm_num)) hη_pos.le
              let φ : ℕ → ℝ := fun j ↦
                if j < 2 * j₀ + 1 then
                  if j % 2 = 0 then α - 2 * ((j / 2 : ℕ) : ℝ) * η
                  else (2 * ((j / 2 : ℕ) : ℝ) + 2) * η
                else φ_t
              refine ⟨2 * j₀ + 1, ?_, φ, by simp [φ], by simp [φ], ?_, ?_⟩
              · have hj_cast : ((2 * j₀ + 1 : ℕ) : ℝ) ≤ ((2 * r + 2 : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : 2 * j₀ + 1 ≤ 2 * r + 2)
                linarith
              · intro j _
                by_cases hj : j < 2 * j₀ + 1
                · simp only [φ, hj, ↓reduceIte]
                  have hm_nn : 0 ≤ 2 * ((j / 2 : ℕ) : ℝ) * η := by positivity
                  by_cases hev : j % 2 = 0
                  · simp only [hev, ↓reduceIte]
                    have h2m_r : 2 * ((j / 2 : ℕ) : ℝ) * η ≤ 2 * (r : ℝ) * η :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                        (by exact_mod_cast (by omega : j / 2 ≤ r)) (by norm_num)) hη_pos.le
                    exact ⟨by linarith, by linarith⟩
                  · simp only [hev, ↓reduceIte]
                    have h2m1_r : 2 * (((j / 2 : ℕ) : ℝ) + 1) * η ≤ 2 * (r : ℝ) * η :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                        (by exact_mod_cast (by omega : j / 2 + 1 ≤ r)) (by norm_num)) hη_pos.le
                    exact ⟨by positivity, by linarith⟩
                · simp only [φ, hj, ↓reduceIte]; exact ⟨hφ0, hφ1⟩
              · intro j hj
                by_cases hj2 : j < 2 * j₀
                · have hj1 : j < 2 * j₀ + 1 := by omega
                  have hj3 : j + 1 < 2 * j₀ + 1 := by omega
                  simp only [φ, hj1, hj3, ↓reduceIte]
                  have hm_nn : 0 ≤ 2 * ((j / 2 : ℕ) : ℝ) * η := by positivity
                  have h2m1_r : 2 * (((j / 2 : ℕ) : ℝ) + 1) * η ≤ 2 * (r : ℝ) * η :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                      (by exact_mod_cast (by omega : j / 2 + 1 ≤ r)) (by norm_num)) hη_pos.le
                  by_cases hev : j % 2 = 0
                  · have hodd : ¬ (j + 1) % 2 = 0 := by omega
                    simp only [hev, hodd, show (j + 1) / 2 = j / 2 by omega, ↓reduceIte]
                    exact ⟨by rw [abs_le]; constructor <;> linarith,
                      le_min (by linarith) (by linarith)⟩
                  · have hev' : (j + 1) % 2 = 0 := by omega
                    simp only [hev, hev', show (j + 1) / 2 = j / 2 + 1 by omega, ↓reduceIte]
                    have hmul_eq : α - 2 * (((j / 2 + 1 : ℕ) : ℝ)) * η =
                        α - (2 * ((j / 2 : ℕ) : ℝ) + 2) * η := by push_cast; ring
                    rw [hmul_eq]
                    exact ⟨by rw [abs_le]; constructor <;> linarith,
                      le_min (by linarith) (by linarith)⟩
                · have hjeq : j = 2 * j₀ := by omega
                  subst hjeq
                  simp only [φ, Nat.lt_add_one, ↓reduceIte, Nat.mul_mod_right,
                    lt_self_iff_false, show 2 * j₀ / 2 = j₀ by omega]
                  have hm_nn : 0 ≤ 2 * (j₀ : ℝ) * η := by positivity
                  exact ⟨by rw [abs_le]; constructor <;> linarith,
                    le_min (by linarith) (by linarith)⟩
            · push Not at hmid
              set j₀ : ℕ := Nat.floor ((α - φ_t) / (2 * η))
              have hj₀_le_r : j₀ ≤ r := by
                have hfl : (j₀ : ℝ) ≤ (α - φ_t) / (2 * η) :=
                  Nat.floor_le (div_nonneg (by linarith) (by positivity))
                have hlt : (j₀ : ℝ) < (r : ℝ) + 1 := by
                  calc (j₀ : ℝ) ≤ (α - φ_t) / (2 * η) := hfl
                    _ ≤ (α - 2 * ((r : ℝ) + 1) * η) / (2 * η) :=
                        div_le_div_of_nonneg_right (by linarith) (by positivity)
                    _ < (2 * ((r : ℝ) + 1) * η) / (2 * η) :=
                        div_lt_div_of_pos_right (by linarith [hr_lt]) (by positivity)
                    _ = (r : ℝ) + 1 := by field_simp
                have hnat : j₀ < r + 1 := by exact_mod_cast hlt
                omega
              have hj₀_le : 2 * (j₀ : ℝ) * η ≤ α - φ_t := by
                have := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (div_nonneg (by linarith)
                  (by positivity)) : (j₀ : ℝ) ≤ (α - φ_t) / (2 * η))
                linarith
              have hj₀_lt : α - φ_t < 2 * ((j₀ : ℝ) + 1) * η := by
                have := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one
                  ((α - φ_t) / (2 * η)))
                linarith
              have h2j0_r : 2 * (j₀ : ℝ) * η ≤ 2 * (r : ℝ) * η :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (by exact_mod_cast hj₀_le_r) (by norm_num)) hη_pos.le
              let φ : ℕ → ℝ := fun j ↦
                if j < 2 * j₀ + 2 then
                  if j % 2 = 0 then α - 2 * ((j / 2 : ℕ) : ℝ) * η
                  else (2 * ((j / 2 : ℕ) : ℝ) + 2) * η
                else φ_t
              refine ⟨2 * j₀ + 2, ?_, φ, by simp [φ], by simp [φ], ?_, ?_⟩
              · have hj_cast : ((2 * j₀ + 2 : ℕ) : ℝ) ≤ ((2 * r + 2 : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : 2 * j₀ + 2 ≤ 2 * r + 2)
                linarith only [hj_cast, hr_bd]
              · intro j _
                by_cases hj : j < 2 * j₀ + 2
                · simp only [φ, hj, ↓reduceIte]
                  have hm_nn : 0 ≤ 2 * ((j / 2 : ℕ) : ℝ) * η := by positivity
                  have h2m_r : 2 * ((j / 2 : ℕ) : ℝ) * η ≤ 2 * (r : ℝ) * η :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                      (by exact_mod_cast (by omega : j / 2 ≤ r)) (by norm_num)) hη_pos.le
                  have hrη : 0 ≤ (r : ℝ) * η := by positivity
                  by_cases hev : j % 2 = 0
                  · simp only [hev, ↓reduceIte]
                    exact ⟨by linarith only [h2m_r, h4r, h4η_le, hrη],
                      by linarith only [hm_nn, hα1]⟩
                  · simp only [hev, ↓reduceIte]
                    exact ⟨by positivity, by linarith only [h2m_r, h4r, h4η_le, hrη, hα1]⟩
                · simp only [φ, hj, ↓reduceIte]; exact ⟨hφ0, hφ1⟩
              · intro j hj
                by_cases hj2 : j < 2 * j₀ + 1
                · have hj1 : j < 2 * j₀ + 2 := by omega
                  have hj3 : j + 1 < 2 * j₀ + 2 := by omega
                  simp only [φ, hj1, hj3, ↓reduceIte]
                  have hm_nn : 0 ≤ 2 * ((j / 2 : ℕ) : ℝ) * η := by positivity
                  have h2m_r : 2 * ((j / 2 : ℕ) : ℝ) * η ≤ 2 * (r : ℝ) * η :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                      (by exact_mod_cast (by omega : j / 2 ≤ r)) (by norm_num)) hη_pos.le
                  have hrη : 0 ≤ (r : ℝ) * η := by positivity
                  by_cases hev : j % 2 = 0
                  · have hodd : ¬ (j + 1) % 2 = 0 := by omega
                    simp only [hev, hodd, show (j + 1) / 2 = j / 2 by omega, ↓reduceIte]
                    exact ⟨by rw [abs_le]; constructor <;>
                        linarith only [h2m_r, h4r, h4η_le, hsum_id, hη_pos, hm_nn, hrη],
                      le_min (by linarith only [h2m_r, h4r, h4η_le, hsum_id, hη_pos, hrη])
                        (by linarith only [hsum_id, hm_nn, hη_pos])⟩
                  · have hev' : (j + 1) % 2 = 0 := by omega
                    have h2m1_r : 2 * (((j / 2 : ℕ) : ℝ) + 1) * η ≤ 2 * (r : ℝ) * η :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                        (by exact_mod_cast (by omega : j / 2 + 1 ≤ r)) (by norm_num)) hη_pos.le
                    simp only [hev, hev', show (j + 1) / 2 = j / 2 + 1 by omega, ↓reduceIte]
                    have hmul_eq : α - 2 * (((j / 2 + 1 : ℕ) : ℝ)) * η =
                        α - (2 * ((j / 2 : ℕ) : ℝ) + 2) * η := by push_cast; ring
                    rw [hmul_eq]
                    exact ⟨by rw [abs_le]; constructor <;>
                        linarith only [h2m1_r, h4r, h4η_le, hsum_id, hη_pos, hm_nn, hrη],
                      le_min (by linarith only [hsum_id, hm_nn, hη_pos])
                        (by linarith only [h2m1_r, h4r, h4η_le, hsum_id, hη_pos, hrη])⟩
                · have hjeq : j = 2 * j₀ + 1 := by omega
                  subst hjeq
                  simp only [φ, Nat.lt_add_one, ↓reduceIte,
                    show (2 * j₀ + 1) % 2 ≠ 0 by omega, lt_self_iff_false,
                    show (2 * j₀ + 1) / 2 = j₀ by omega]
                  have hm_nn : 0 ≤ 2 * (j₀ : ℝ) * η := by positivity
                  exact ⟨by rw [abs_le]; constructor <;>
                      linarith only [hj₀_le, hj₀_lt, hsum_id, hη_pos, h1, hφ0],
                    le_min (by linarith only [hsum_id, hm_nn, hη_pos, hφ_a])
                      (by linarith only [hj₀_le, hj₀_lt, hsum_id, hη_pos])⟩

/-- **Uniform `O(1)`-step 2D unitary reachability (Form B)**:
Given orthonormal `e₁, e₂`, a unit state `w₀ = a₁ • e₁ + a₂ • e₂`, and `W` unitary
with `W e₁ = e₁`, `W e₂ = z e₂` (`‖z‖ = 1`), and `ε ≤ ‖⟪w₀, W w₀⟫_ℂ‖ ≤ 1 - ε`,
for `ε > 0` there exist `(p, γ, θ)` with `p ≤ ⌈π / (2 * min (√(2ε)) ε)⌉ + 3`
preparing `e₁` from `w₀` via `∏ (phaseOp w₀ (θ k) * W)`. -/
theorem twoDim_reach_of_unitary_bounded {V : Type*} [Fintype V] [DecidableEq V]
    {e₁ e₂ w₀ : EuclideanSpace ℂ V}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℂ = 0)
    {a₁ a₂ : ℂ} (hw₀ : w₀ = a₁ • e₁ + a₂ • e₂) (hw₀_norm : ‖w₀‖ = 1)
    {W : Matrix V V ℂ} (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1)
    {z : ℂ} (_ : ‖z‖ = 1)
    (hWe₁ : Matrix.toEuclideanLin W e₁ = e₁)
    (hWe₂ : Matrix.toEuclideanLin W e₂ = z • e₂)
    {ε : ℝ} (hε : 0 < ε)
    (hlo : ε ≤ ‖⟪w₀, Matrix.toEuclideanLin W w₀⟫_ℂ‖)
    (hhi : ‖⟪w₀, Matrix.toEuclideanLin W w₀⟫_ℂ‖ ≤ 1 - ε) :
    ∃ (p : ℕ) (γ : ℝ) (θ : Fin p → ℝ),
      (p : ℝ) ≤ Real.pi / (2 * min (Real.sqrt (2 * ε)) ε) + 3 ∧
      e₁ = Complex.exp (-Complex.I * (γ : ℂ)) •
        Matrix.toEuclideanLin (finProd fun k : Fin p ↦ phaseOp w₀ (θ k) * W) w₀ := by
  have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₁]; norm_num
  have he₂₂ : ⟪e₂, e₂⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₂]; norm_num
  have he₂₁ : ⟪e₂, e₁⟫_ℂ = 0 := by rw [← inner_conj_symm, horth]; simp
  have ha_sq : ‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 = 1 := by
    have h1 : ⟪w₀, w₀⟫_ℂ = starRingEnd ℂ a₁ * a₁ + starRingEnd ℂ a₂ * a₂ := by
      conv_lhs => rw [hw₀]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, he₁₁,
        he₂₂, horth, he₂₁, mul_one, mul_zero, add_zero, zero_add]
      ring
    rw [inner_self_eq_norm_sq_to_K, Complex.conj_mul', Complex.conj_mul'] at h1
    have h1' :
        ((‖w₀‖ ^ 2 : ℝ) : ℂ) = ((‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; exact h1
    rw [← Complex.ofReal_injective h1', hw₀_norm, one_pow]
  have ha₁_le : ‖a₁‖ ≤ 1 := by
    nlinarith only [ha_sq, norm_nonneg a₁, sq_nonneg ‖a₂‖]
  have ha₂_le : ‖a₂‖ ≤ 1 := by
    nlinarith only [ha_sq, norm_nonneg a₂, sq_nonneg ‖a₁‖]
  have hm_pos : 0 < min (Real.sqrt (2 * ε)) ε := lt_min (Real.sqrt_pos.mpr (by positivity)) hε
  by_cases ha₂_zero : a₂ = 0
  · have ha₁_norm : ‖a₁‖ = 1 := by
      rw [ha₂_zero, norm_zero, zero_pow (by omega), add_zero] at ha_sq
      nlinarith only [ha_sq, norm_nonneg a₁]
    obtain ⟨γ, hγ⟩ :=
      @exists_phase_between_of_norm_eq 1 a₁ one_ne_zero (by rw [norm_one, ha₁_norm])
    refine ⟨0, γ, Fin.elim0, ?_, ?_⟩
    · have h0 : 0 ≤ Real.pi / (2 * min (Real.sqrt (2 * ε)) ε) := by positivity
      linarith only [h0]
    · rw [finProd_zero, toEuclideanLin_one_apply, hw₀, ha₂_zero, zero_smul, add_zero,
        smul_smul, hγ, mul_one, ← Complex.exp_add,
        show -Complex.I * (γ : ℂ) + Complex.I * (γ : ℂ) = 0 by ring,
        Complex.exp_zero, one_smul]
  · set w₀p : EuclideanSpace ℂ V :=
        (-starRingEnd ℂ a₂) • e₁ + (starRingEnd ℂ a₁) • e₂
    have hwp_norm : ‖w₀p‖ = 1 := by
      have hsq : ‖w₀p‖ ^ 2 = 1 := by
        have h1 : ⟪w₀p, w₀p⟫_ℂ =
            starRingEnd ℂ (-starRingEnd ℂ a₂) * (-starRingEnd ℂ a₂) +
            starRingEnd ℂ (starRingEnd ℂ a₁) * (starRingEnd ℂ a₁) := by
          simp only [w₀p, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            he₁₁, he₂₂, horth, he₂₁, mul_one, mul_zero, add_zero, zero_add]
          ring
        have hsimp :
            starRingEnd ℂ (-starRingEnd ℂ a₂) * (-starRingEnd ℂ a₂) +
              starRingEnd ℂ (starRingEnd ℂ a₁) * (starRingEnd ℂ a₁) =
            starRingEnd ℂ a₁ * a₁ + starRingEnd ℂ a₂ * a₂ := by
          simp only [map_neg, Complex.conj_conj, neg_mul_neg]
          ring
        rw [hsimp, inner_self_eq_norm_sq_to_K, Complex.conj_mul', Complex.conj_mul'] at h1
        have h1' :
            ((‖w₀p‖ ^ 2 : ℝ) : ℂ) = ((‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; exact h1
        rw [Complex.ofReal_injective h1', ha_sq]
      nlinarith only [hsq, norm_nonneg w₀p]
    have hwwp_orth : ⟪w₀, w₀p⟫_ℂ = 0 := by
      rw [hw₀]
      simp only [w₀p, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        he₁₁, he₂₂, horth, he₂₁, mul_one, mul_zero, add_zero, zero_add]
      ring
    have he₁_in_w : e₁ = (starRingEnd ℂ a₁) • w₀ + (-a₂) • w₀p := by
      rw [hw₀]
      simp only [w₀p, smul_add, smul_smul]
      have hc1 : starRingEnd ℂ a₁ * a₁ + (-a₂) * (-starRingEnd ℂ a₂) = 1 := by
        rw [neg_mul_neg, mul_comm a₂, Complex.conj_mul', Complex.conj_mul']
        exact_mod_cast ha_sq
      have hc2 : starRingEnd ℂ a₁ * a₂ + (-a₂) * starRingEnd ℂ a₁ = 0 := by ring
      rw [add_add_add_comm, ← add_smul, ← add_smul, hc1, hc2, one_smul, zero_smul, add_zero]
    have he₂_in_w : e₂ = (starRingEnd ℂ a₂) • w₀ + a₁ • w₀p := by
      rw [hw₀]
      simp only [w₀p, smul_add, smul_smul]
      have hc1 : starRingEnd ℂ a₂ * a₁ + a₁ * (-starRingEnd ℂ a₂) = 0 := by ring
      have hc2 : starRingEnd ℂ a₂ * a₂ + a₁ * starRingEnd ℂ a₁ = 1 := by
        rw [mul_comm a₁, Complex.conj_mul', Complex.conj_mul']
        exact_mod_cast (add_comm (‖a₁‖ ^ 2) (‖a₂‖ ^ 2) ▸ ha_sq)
      rw [add_add_add_comm, ← add_smul, ← add_smul, hc1, hc2, zero_smul, one_smul, zero_add]
    have hspan_eq : Submodule.span ℂ ({w₀, w₀p} : Set (EuclideanSpace ℂ V)) =
        Submodule.span ℂ ({e₁, e₂} : Set (EuclideanSpace ℂ V)) := by
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro v (rfl | rfl)
        · rw [hw₀]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert _ _))) (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert_of_mem _ rfl)))
        · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert _ _))) (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert_of_mem _ rfl)))
      · rw [Submodule.span_le]
        rintro v (rfl | rfl)
        · rw [he₁_in_w]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert _ _))) (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert_of_mem _ rfl)))
        · rw [he₂_in_w]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert _ _))) (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert_of_mem _ rfl)))
    have hW_span : ∀ v, v ∈ Submodule.span ℂ ({w₀, w₀p} : Set (EuclideanSpace ℂ V)) →
        Matrix.toEuclideanLin W v ∈
          Submodule.span ℂ ({w₀, w₀p} : Set (EuclideanSpace ℂ V)) := by
      intro v hv
      rw [hspan_eq, Submodule.mem_span_pair] at hv ⊢
      obtain ⟨c₁, c₂, rfl⟩ := hv
      refine ⟨c₁, c₂ * z, ?_⟩
      rw [map_add, map_smul, map_smul, hWe₁, hWe₂, smul_smul]
    set α : ℝ := Real.arccos ‖⟪w₀, Matrix.toEuclideanLin W w₀⟫_ℂ‖
    have hα_pos : 0 < α := Real.arccos_pos.mpr (by linarith only [hε, hhi])
    have hα_lt : α < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (by linarith only [hε, hlo])
    have hα_eq : ‖⟪w₀, Matrix.toEuclideanLin W w₀⟫_ℂ‖ = Real.cos α :=
      (Real.cos_arccos (by linarith [norm_nonneg ⟪w₀, Matrix.toEuclideanLin W w₀⟫_ℂ])
        (by linarith only [hε, hhi])).symm
    have hcos_le : Real.sqrt (2 * ε) ≤ α := by
      have h1 : 1 - Real.cos α ≥ ε := by linarith only [hα_eq, hhi]
      have h2 : 1 - Real.cos α ≤ α ^ 2 / 2 := by
        have hsin : Real.sin (α / 2) ≤ α / 2 := Real.sin_le (by linarith only [hα_pos])
        have hcos : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
          have := Real.cos_two_mul (α / 2)
          rw [show 2 * (α / 2) = α by ring] at this
          linarith [Real.cos_sq_add_sin_sq (α / 2)]
        have hsin_nn : 0 ≤ Real.sin (α / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hα_pos])
            (by linarith only [hα_lt, Real.pi_pos])
        nlinarith only [hsin, hcos, hsin_nn, sq_nonneg (α / 2)]
      rw [Real.sqrt_le_left hα_pos.le]
      linarith only [h1, h2]
    have hη_le : ε ≤ Real.pi / 2 - α := by
      have hsin : Real.cos α = Real.sin (Real.pi / 2 - α) := (Real.sin_pi_div_two_sub α).symm
      have h3 : Real.sin (Real.pi / 2 - α) ≤ Real.pi / 2 - α :=
        Real.sin_le (by linarith only [hα_lt])
      linarith only [hlo, hα_eq, hsin, h3]
    have hm_le : min (Real.sqrt (2 * ε)) ε ≤ min α (Real.pi / 2 - α) := le_min
      (le_trans (min_le_left _ _) hcos_le) (le_trans (min_le_right _ _) hη_le)
    set φ_t : ℝ := Real.arccos ‖a₁‖
    have hφt0 : 0 ≤ φ_t := Real.arccos_nonneg _
    have hφt1 : φ_t ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (norm_nonneg a₁)
    obtain ⟨k, hk_bd, φ, hφ0, hφk, hφ_mem, hφ_step⟩ :=
      exists_reach_chain α φ_t hα_pos hα_lt hφt0 hφt1
    obtain ⟨θ_chain, x, y, hx, hy, hchain⟩ := twoDim_angle_chain he₁ he₂ horth hw₀_norm
      hwp_norm hwwp_orth hW hW' hW_span α hα_pos hα_lt hα_eq φ hφ0 hφ_mem hφ_step
    dsimp only [φ_t] at hφk
    rw [hφk, Real.cos_arccos (by linarith [norm_nonneg a₁]) ha₁_le] at hx
    rw [hφk, Real.sin_arccos, show Real.sqrt (1 - ‖a₁‖ ^ 2) = ‖a₂‖ by
      have hsq : 1 - ‖a₁‖ ^ 2 = ‖a₂‖ ^ 2 := by linarith only [ha_sq]
      rw [hsq, Real.sqrt_sq (norm_nonneg a₂)]] at hy
    have hnorm_y : ‖-a₂‖ = ‖y‖ := by rw [norm_neg, hy]
    obtain ⟨γ, hγ⟩ := exists_phase_between_of_norm_eq (neg_ne_zero.mpr ha₂_zero) hnorm_y
    have hθ_last_exists : ∃ θ_last : ℝ,
        Complex.exp (-Complex.I * (θ_last : ℂ)) * x =
          Complex.exp (Complex.I * (γ : ℂ)) * starRingEnd ℂ a₁ := by
      by_cases hx0 : x = 0
      · have ha1_0 : a₁ = 0 := by
          have : ‖a₁‖ = 0 := by rw [← hx, hx0, norm_zero]
          exact norm_eq_zero.mp this
        refine ⟨0, ?_⟩
        simp [hx0, ha1_0]
      · have hnorm_x :
            ‖x‖ = ‖Complex.exp (Complex.I * (γ : ℂ)) * starRingEnd ℂ a₁‖ := by
          rw [norm_mul, show Complex.I * (γ : ℂ) = (γ : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, RCLike.norm_conj, hx]
        obtain ⟨φ_x, hφ_x⟩ := exists_phase_between_of_norm_eq hx0 hnorm_x
        exact ⟨-φ_x, by
          rw [show -Complex.I * ((-φ_x : ℝ) : ℂ) = Complex.I * (φ_x : ℂ) by push_cast; ring]
          exact hφ_x.symm⟩
    obtain ⟨θ_last, hθ_last⟩ := hθ_last_exists
    have hphase_act : Matrix.toEuclideanLin (phaseOp w₀ θ_last) (x • w₀ + y • w₀p) =
        Complex.exp (Complex.I * (γ : ℂ)) • e₁ := by
      rw [map_add, map_smul, map_smul, toEuclideanLin_phaseOp_self hw₀_norm,
        toEuclideanLin_phaseOp_of_inner_eq_zero hwwp_orth, smul_smul, mul_comm x _,
        hθ_last, hγ, he₁_in_w]
      simp only [smul_add, smul_smul]
    refine ⟨k + 1, γ, Fin.cons θ_last θ_chain, ?_, ?_⟩
    · have hmono : Real.pi / (2 * min α (Real.pi / 2 - α)) ≤
          Real.pi / (2 * min (Real.sqrt (2 * ε)) ε) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith only [hm_le])
      push_cast; linarith only [hk_bd, hmono]
    · rw [← phase_walk_rebracket w₀ W θ_last θ_chain, Matrix.mul_assoc,
        toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hchain, hphase_act, smul_smul,
        ← Complex.exp_add, show -Complex.I * (γ : ℂ) + Complex.I * (γ : ℂ) = 0 by ring,
        Complex.exp_zero, one_smul]

end BoundedTwoDimReach

end Papers.arxiv_2307_16133

