module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Alternating Proximity Mapping
   Method for Convex-Concave Saddle-Point Problems", arXiv:2305.17340,
   https://arxiv.org/abs/2305.17340. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2305_17340.Algorithm
public import Papers.arxiv_2305_17340.Defs

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Bilinear-Coupled Cauchy–Schwarz and Telescoping Bounds (`arXiv:2305.17340`, Section 4)

This module formalizes the bilinear-coupled Cauchy–Schwarz estimates, six-term telescoping sums,
step-size telescoping corollaries, and averaged objective gap
bounds for Hui Ouyang's *Alternating Proximity Mapping Method for
Convex-Concave Saddle-Point Problems* (`arXiv:2305.17340`).

## Main declarations

* `Papers.arxiv_2305_17340.cs_ineq_one`, `Papers.arxiv_2305_17340.cs_ineq_two`,
  `Papers.arxiv_2305_17340.cs_ineq_three`, `Papers.arxiv_2305_17340.cs_ineq_four`.
* `Papers.arxiv_2305_17340.lemma_multiple_f_ineq_step`,
  `Papers.arxiv_2305_17340.lemma_multiple_f_ineq_sum_inner`,
  `Papers.arxiv_2305_17340.lemma_multiple_f_ineq_sum`,
  `Papers.arxiv_2305_17340.lemma_multiple_f_ineq_sum_le_inner`,
  `Papers.arxiv_2305_17340.lemma_multiple_f_ineq_sum_le`,
  `Papers.arxiv_2305_17340.lemma_multiple_f_ineq_sum_le_zero_inner`,
  `Papers.arxiv_2305_17340.lemma_multiple_f_ineq_sum_le_zero`.
* `Papers.arxiv_2305_17340.corollary_sumnormsumf_inner`,
  `Papers.arxiv_2305_17340.corollary_sumnormsumf`.
* `Papers.arxiv_2305_17340.corollary_betaialphai_1_ineq_inner`,
  `Papers.arxiv_2305_17340.corollary_betaialphai_1_ineq`,
  `Papers.arxiv_2305_17340.corollary_betaialphai_1_ineq_zero_inner`,
  `Papers.arxiv_2305_17340.corollary_betaialphai_1_ineq_zero`.
* `Papers.arxiv_2305_17340.step_y_of_variational`,
  `Papers.arxiv_2305_17340.step_x_of_variational`,
  `Papers.arxiv_2305_17340.corollary_ineqxy_of_norm_le`,
  `Papers.arxiv_2305_17340.corollary_ineqxy_zero_of_norm_le`,
  `Papers.arxiv_2305_17340.corollary_ineqxy_saddle_zero_of_norm_le`.
* `Papers.arxiv_2305_17340.fBilinear_apmmAvg_sub_le`,
  `Papers.arxiv_2305_17340.lemma_f_sub_f_bounded_of_norm_le`,
  `Papers.arxiv_2305_17340.fBilinear_apmmAvg_sub_saddle_le_of_norm_le`,
  `Papers.arxiv_2305_17340.fBilinear_saddle_sub_apmmAvg_le_of_norm_le`.

## Source correspondence

* `ccspp_proximity.tex` (Section 4, lines 1439–1765): `\label{lemma:CSInequalities}`,
  `\label{lemma:f-fbounded}`.

## Formalization Notes

* None in Section 4 (`L1439–1765`).
-/

public section

open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2305_17340

open Finset

/-! ### Private Finset and inner-product helpers -/

section Helpers

private lemma abs_inner_op_le_half_norm_sq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂) :
    |⟪K u, v⟫_ℝ| ≤ (‖K‖ / 2) * ‖u‖ ^ 2 + (‖K‖ / 2) * ‖v‖ ^ 2 := by
  have hcs : |⟪K u, v⟫_ℝ| ≤ ‖K u‖ * ‖v‖ := abs_real_inner_le_norm (K u) v
  have hop : ‖K u‖ * ‖v‖ ≤ ‖K‖ * ‖u‖ * ‖v‖ :=
    mul_le_mul_of_nonneg_right (K.le_opNorm u) (norm_nonneg v)
  have hsq : 0 ≤ (‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
  have hK : 0 ≤ ‖K‖ := norm_nonneg K
  nlinarith

private lemma sum_Ico_split_last (φ : ℕ → ℝ) {p k : ℕ} (hpk : p ≤ k) :
    ∑ i ∈ Ico p (k + 1), φ i = ∑ i ∈ Ico p k, φ i + φ k := by
  have hIco : Ico p (k + 1) = Ico p k ∪ {k} := by
    rw [← Nat.Ico_succ_singleton, Finset.Ico_union_Ico_eq_Ico hpk (Nat.le_succ k)]
  have hk_not : k ∉ Ico p k := by simp
  rw [hIco, sum_union (Finset.disjoint_singleton_right.mpr hk_not), sum_singleton]

private lemma sum_Ico_sub_succ (φ : ℕ → ℝ) {p k : ℕ} (hpk : p ≤ k) :
    ∑ i ∈ Ico p (k + 1), (φ (i + 1) - φ i) = φ (k + 1) - φ p := by
  induction k, hpk using Nat.le_induction with
  | base => rw [Nat.Ico_succ_singleton, sum_singleton]
  | succ m hm ih => rw [sum_Ico_split_last _ (Nat.le_succ_of_le hm), ih]; ring

private lemma sum_Ico_telescope_down (φ : ℕ → ℝ) {p k : ℕ} (hpk : p ≤ k) :
    ∑ i ∈ Ico p (k + 1), (φ i - φ (i + 1)) = φ p - φ (k + 1) := by
  have hneg : ∑ i ∈ Ico p (k + 1), (φ i - φ (i + 1)) =
      -∑ i ∈ Ico p (k + 1), (φ (i + 1) - φ i) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ ↦ by ring
  rw [hneg, sum_Ico_sub_succ φ hpk]; ring

private lemma sum_Ico_shiftPrev_norm_sq {H : Type*} [NormedAddCommGroup H]
    (s : ℕ → H) {p k : ℕ} (hpk : p ≤ k) :
    ∑ i ∈ Ico p (k + 1), ‖s i - shiftPrev s i‖ ^ 2 =
      ∑ i ∈ Ico p k, ‖s i - s (i + 1)‖ ^ 2 + ‖shiftPrev s p - s p‖ ^ 2 := by
  induction k, hpk using Nat.le_induction with
  | base =>
    rw [Nat.Ico_succ_singleton, sum_singleton, Ico_self, sum_empty, zero_add, norm_sub_rev]
  | succ m hm ih =>
    conv_lhs => rw [sum_Ico_split_last _ (Nat.le_succ_of_le hm)]
    conv_rhs => rw [sum_Ico_split_last _ hm]
    rw [shiftPrev_succ, norm_sub_rev (s (m + 1)) (s m), ih]; ring

private lemma norm_smul_sub_sq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (c : ℝ) (u v : H) :
    ‖c • (u - v)‖ ^ 2 = c ^ 2 * ‖v - u‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev]

private lemma inv_succ_sum_one (k : ℕ) : ∑ _i ∈ range (k + 1), ((k : ℝ) + 1)⁻¹ = 1 := by
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_inv_cancel₀ (by positivity)

private lemma apmmAvg_mem_convex_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    {s : ℕ → H} {C : Set H} (hs : ∀ i, s (i + 1) ∈ C) (hC : Convex ℝ C) (k : ℕ) :
    apmmAvg s k ∈ C := by
  rw [apmmAvg_apply, smul_sum]
  exact hC.sum_mem (fun _ _ ↦ by positivity) (inv_succ_sum_one k) (fun i _ ↦ hs i)

private lemma div_two_succ_eq (k : ℕ) (a b c t₀ t₁ s₀ : ℝ) :
    (1 / (2 * ((k : ℝ) + 1))) * (a / t₀ - b / t₁ + c / s₀) =
      (1 / (2 * t₀ * ((k : ℝ) + 1))) * a - (1 / (2 * t₁ * ((k : ℝ) + 1))) * b +
        (1 / (2 * s₀ * ((k : ℝ) + 1))) * c := by
  simp only [div_eq_mul_inv, mul_inv]; ring

end Helpers

/-! ### Lemma 4.4: Cauchy–Schwarz bounds -/

section CauchySchwarzBounds

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Lemma 4.4(i)**: Cauchy–Schwarz / Young bound on
`⟪K (x^k - x^{k-1}), y^k - y^{k+1}⟫`. -/
theorem cs_ineq_one (K : H₁ →L[ℝ] H₂) (xSeq : ℕ → H₁) (ySeq : ℕ → H₂) (k : ℕ) :
    |⟪K (xSeq k - shiftPrev xSeq k), ySeq k - ySeq (k + 1)⟫_ℝ| ≤
      (‖K‖ / 2) * ‖xSeq k - shiftPrev xSeq k‖ ^ 2 +
        (‖K‖ / 2) * ‖ySeq k - ySeq (k + 1)‖ ^ 2 :=
  abs_inner_op_le_half_norm_sq K (xSeq k - shiftPrev xSeq k) (ySeq k - ySeq (k + 1))

/-- **Lemma 4.4(ii)**: weighted Cauchy–Schwarz bound on
`⟪K (x^{k+1} - x^k), y^{k+1} - y⟫` using the adjoint `K^*` and `‖K^*‖ = ‖K‖`. -/
theorem cs_ineq_two [CompleteSpace H₁] [CompleteSpace H₂]
    (K : H₁ →L[ℝ] H₂) (τ : ℕ → ℝ≥0) (xSeq : ℕ → H₁) (ySeq : ℕ → H₂)
    (y : H₂) (k : ℕ) (hτ : 0 < τ k) :
    |⟪K (xSeq (k + 1) - xSeq k), ySeq (k + 1) - y⟫_ℝ| ≤
      ‖xSeq (k + 1) - xSeq k‖ ^ 2 / (2 * (τ k : ℝ)) +
        (‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖ySeq (k + 1) - y‖ ^ 2 := by
  set u := xSeq (k + 1) - xSeq k
  set v := ySeq (k + 1) - y
  set t : ℝ := (τ k : ℝ)
  have ht : 0 < t := NNReal.coe_pos.mpr hτ
  have hnorm : ‖K.adjoint v‖ ≤ ‖K‖ * ‖v‖ := by
    calc ‖K.adjoint v‖ ≤ ‖K.adjoint‖ * ‖v‖ := K.adjoint.le_opNorm v
      _ = ‖K‖ * ‖v‖ := by rw [LinearIsometryEquiv.norm_map]
  have hprod : |⟪K u, v⟫_ℝ| ≤ ‖u‖ * (‖K‖ * ‖v‖) := by
    rw [← K.adjoint_inner_right u v]
    exact (abs_real_inner_le_norm u (K.adjoint v)).trans
      (mul_le_mul_of_nonneg_left hnorm (norm_nonneg u))
  have hsq : 0 ≤ (‖u‖ - t * (‖K‖ * ‖v‖)) ^ 2 := sq_nonneg _
  have h2t : 2 * t * (‖u‖ * (‖K‖ * ‖v‖)) ≤ ‖u‖ ^ 2 + t ^ 2 * ‖K‖ ^ 2 * ‖v‖ ^ 2 := by nlinarith
  have hdiv : (2 * t * (‖u‖ * (‖K‖ * ‖v‖))) / (2 * t) ≤
      (‖u‖ ^ 2 + t ^ 2 * ‖K‖ ^ 2 * ‖v‖ ^ 2) / (2 * t) :=
    div_le_div_of_nonneg_right h2t (by positivity)
  have ht0 : t ≠ 0 := ht.ne'
  have hL : (2 * t * (‖u‖ * (‖K‖ * ‖v‖))) / (2 * t) = ‖u‖ * (‖K‖ * ‖v‖) := by
    field_simp [ht0]
  have hR : (‖u‖ ^ 2 + t ^ 2 * ‖K‖ ^ 2 * ‖v‖ ^ 2) / (2 * t) =
      ‖u‖ ^ 2 / (2 * t) + (‖K‖ ^ 2 * t / 2) * ‖v‖ ^ 2 := by
    field_simp [ht0]
  linarith

/-- **Lemma 4.4(iii)**: Cauchy–Schwarz bound on
`(1 - \alpha_{k-1}) ⟪K (x^k - x^{k-1}), y^{k+1} - y⟫`. -/
theorem cs_ineq_three (K : H₁ →L[ℝ] H₂) (α : ℤ → ℝ)
    (xSeq : ℕ → H₁) (ySeq : ℕ → H₂) (y : H₂) (k : ℕ) :
    |(1 - α ((k : ℤ) - 1)) * ⟪K (xSeq k - shiftPrev xSeq k), ySeq (k + 1) - y⟫_ℝ| ≤
      (‖K‖ / 2) * ‖xSeq k - shiftPrev xSeq k‖ ^ 2 +
        (‖K‖ / 2) * ‖(1 - α ((k : ℤ) - 1)) • (ySeq (k + 1) - y)‖ ^ 2 := by
  rw [← inner_smul_right]
  exact abs_inner_op_le_half_norm_sq K (xSeq k - shiftPrev xSeq k)
    ((1 - α ((k : ℤ) - 1)) • (ySeq (k + 1) - y))

/-- **Lemma 4.4(iv)**: Cauchy–Schwarz bound on
`\beta_k ⟪K (x^{k+1} - x), y^{k+1} - y^k⟫`. -/
theorem cs_ineq_four (K : H₁ →L[ℝ] H₂) (β : ℕ → ℝ)
    (xSeq : ℕ → H₁) (ySeq : ℕ → H₂) (x : H₁) (k : ℕ) :
    |β k * ⟪K (xSeq (k + 1) - x), ySeq (k + 1) - ySeq k⟫_ℝ| ≤
      (‖K‖ / 2) * ‖β k • (xSeq (k + 1) - x)‖ ^ 2 +
        (‖K‖ / 2) * ‖ySeq (k + 1) - ySeq k‖ ^ 2 := by
  rw [← real_inner_smul_left, ← map_smul]
  exact abs_inner_op_le_half_norm_sq K (β k • (xSeq (k + 1) - x)) (ySeq (k + 1) - ySeq k)

end CauchySchwarzBounds

/-! ### Lemma 4.5: Telescoping six-term identities and bounds -/

section MultipleFIneq

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal)
  (τ : ℕ → ℝ≥0) (α : ℤ → ℝ) (β : ℕ → ℝ)
  (xSeq : ℕ → H₁) (ySeq : ℕ → H₂) (x : H₁) (y : H₂)

/-- **Lemma 4.5(i)**: six-term `fBilinear` identity at step `k`
expressed via two inner-product differences. -/
theorem lemma_multiple_f_ineq_step (k : ℕ) :
    fBilinear K g h (xSeq (k + 1)) y - fBilinear K g h (apmmXBar xSeq α k) y +
        fBilinear K g h (apmmXBar xSeq α k) (ySeq (k + 1)) - fBilinear K g h x (ySeq (k + 1)) -
        fBilinear K g h (xSeq (k + 1)) (apmmYBar ySeq β (k + 1)) +
        fBilinear K g h x (apmmYBar ySeq β (k + 1)) =
      -(⟪K (xSeq (k + 1) - apmmXBar xSeq α k), ySeq (k + 1) - y⟫_ℝ -
        ⟪K (xSeq (k + 1) - x), ySeq (k + 1) - apmmYBar ySeq β (k + 1)⟫_ℝ) := by
  have hsix := fBilinear_six_term_eq K g h (xSeq (k + 1)) (apmmXBar xSeq α k) x
    (apmmYBar ySeq β (k + 1)) y (ySeq (k + 1))
  linarith

private lemma inner_step_decomp (i : ℕ) :
    ⟪K (xSeq (i + 1) - apmmXBar xSeq α i), ySeq (i + 1) - y⟫_ℝ -
        ⟪K (xSeq (i + 1) - x), ySeq (i + 1) - apmmYBar ySeq β (i + 1)⟫_ℝ =
      (⟪K (xSeq (i + 1) - xSeq i), ySeq (i + 1) - y⟫_ℝ -
          ⟪K (xSeq i - shiftPrev xSeq i), ySeq i - y⟫_ℝ) +
        ⟪K (xSeq i - shiftPrev xSeq i), ySeq i - ySeq (i + 1)⟫_ℝ +
        (1 - α ((i : ℤ) - 1)) * ⟪K (xSeq i - shiftPrev xSeq i), ySeq (i + 1) - y⟫_ℝ +
        β i * ⟪K (xSeq (i + 1) - x), ySeq (i + 1) - ySeq i⟫_ℝ := by
  rw [apmmXBar_eq_add_shiftPrev, apmmYBar_succ]
  have hx1 : xSeq (i + 1) - (xSeq i + α ((i : ℤ) - 1) • (xSeq i - shiftPrev xSeq i)) =
      (xSeq (i + 1) - xSeq i) - α ((i : ℤ) - 1) • (xSeq i - shiftPrev xSeq i) := by abel
  have hy1 : ySeq (i + 1) - (ySeq (i + 1) + β i • (ySeq (i + 1) - ySeq i)) =
      -(β i • (ySeq (i + 1) - ySeq i)) := by abel
  have hy2 : ySeq i - y = (ySeq i - ySeq (i + 1)) + (ySeq (i + 1) - y) := by abel
  rw [hx1, hy1, map_sub, map_smul, inner_sub_left, inner_smul_left,
    inner_neg_right, inner_smul_right]
  simp only [RCLike.conj_to_real]
  have hsplit : ⟪K (xSeq i - shiftPrev xSeq i), ySeq i - y⟫_ℝ =
      ⟪K (xSeq i - shiftPrev xSeq i), ySeq i - ySeq (i + 1)⟫_ℝ +
        ⟪K (xSeq i - shiftPrev xSeq i), ySeq (i + 1) - y⟫_ℝ := by
    rw [hy2, inner_add_right]
  linarith

/-- **Lemma 4.5(ii) (`\label{lemma:MultiplefIneq:sum}`, inner-product form)**: telescoping sum
identity over `i ∈ Ico p (k + 1)` (`p ≤ k`). -/
theorem lemma_multiple_f_ineq_sum_inner {p k : ℕ} (hpk : p ≤ k) :
    -∑ i ∈ Ico p (k + 1),
        (⟪K (xSeq (i + 1) - apmmXBar xSeq α i), ySeq (i + 1) - y⟫_ℝ -
          ⟪K (xSeq (i + 1) - x), ySeq (i + 1) - apmmYBar ySeq β (i + 1)⟫_ℝ) =
      -⟪K (xSeq (k + 1) - xSeq k), ySeq (k + 1) - y⟫_ℝ +
        ⟪K (xSeq p - shiftPrev xSeq p), ySeq p - y⟫_ℝ -
        ∑ i ∈ Ico p (k + 1), ⟪K (xSeq i - shiftPrev xSeq i), ySeq i - ySeq (i + 1)⟫_ℝ -
        ∑ i ∈ Ico p (k + 1),
          (1 - α ((i : ℤ) - 1)) * ⟪K (xSeq i - shiftPrev xSeq i), ySeq (i + 1) - y⟫_ℝ -
        ∑ i ∈ Ico p (k + 1), β i * ⟪K (xSeq (i + 1) - x), ySeq (i + 1) - ySeq i⟫_ℝ := by
  have hsum : ∑ i ∈ Ico p (k + 1),
      (⟪K (xSeq (i + 1) - apmmXBar xSeq α i), ySeq (i + 1) - y⟫_ℝ -
        ⟪K (xSeq (i + 1) - x), ySeq (i + 1) - apmmYBar ySeq β (i + 1)⟫_ℝ) =
      ∑ i ∈ Ico p (k + 1),
        (⟪K (xSeq (i + 1) - xSeq i), ySeq (i + 1) - y⟫_ℝ -
          ⟪K (xSeq i - shiftPrev xSeq i), ySeq i - y⟫_ℝ) +
      ∑ i ∈ Ico p (k + 1), ⟪K (xSeq i - shiftPrev xSeq i), ySeq i - ySeq (i + 1)⟫_ℝ +
      ∑ i ∈ Ico p (k + 1),
        (1 - α ((i : ℤ) - 1)) * ⟪K (xSeq i - shiftPrev xSeq i), ySeq (i + 1) - y⟫_ℝ +
      ∑ i ∈ Ico p (k + 1), β i * ⟪K (xSeq (i + 1) - x), ySeq (i + 1) - ySeq i⟫_ℝ := by
    simp_rw [inner_step_decomp K α β xSeq ySeq x y, sum_add_distrib]
  have htel : ∑ i ∈ Ico p (k + 1),
      (⟪K (xSeq (i + 1) - xSeq i), ySeq (i + 1) - y⟫_ℝ -
        ⟪K (xSeq i - shiftPrev xSeq i), ySeq i - y⟫_ℝ) =
      ⟪K (xSeq (k + 1) - xSeq k), ySeq (k + 1) - y⟫_ℝ -
        ⟪K (xSeq p - shiftPrev xSeq p), ySeq p - y⟫_ℝ := by
    simpa only [shiftPrev_succ] using
      sum_Ico_sub_succ (fun i ↦ ⟪K (xSeq i - shiftPrev xSeq i), ySeq i - y⟫_ℝ) hpk
  linarith

/-- **Lemma 4.5(ii)**: telescoping six-term `fBilinear` sum
identity over `i ∈ Ico p (k + 1)` (`p ≤ k`). -/
theorem lemma_multiple_f_ineq_sum {p k : ℕ} (hpk : p ≤ k) :
    ∑ i ∈ Ico p (k + 1),
        (fBilinear K g h (xSeq (i + 1)) y - fBilinear K g h (apmmXBar xSeq α i) y +
          fBilinear K g h (apmmXBar xSeq α i) (ySeq (i + 1)) - fBilinear K g h x (ySeq (i + 1)) -
          fBilinear K g h (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) +
          fBilinear K g h x (apmmYBar ySeq β (i + 1))) =
      -⟪K (xSeq (k + 1) - xSeq k), ySeq (k + 1) - y⟫_ℝ +
        ⟪K (xSeq p - shiftPrev xSeq p), ySeq p - y⟫_ℝ -
        ∑ i ∈ Ico p (k + 1), ⟪K (xSeq i - shiftPrev xSeq i), ySeq i - ySeq (i + 1)⟫_ℝ -
        ∑ i ∈ Ico p (k + 1),
          (1 - α ((i : ℤ) - 1)) * ⟪K (xSeq i - shiftPrev xSeq i), ySeq (i + 1) - y⟫_ℝ -
        ∑ i ∈ Ico p (k + 1), β i * ⟪K (xSeq (i + 1) - x), ySeq (i + 1) - ySeq i⟫_ℝ := by
  simp_rw [lemma_multiple_f_ineq_step K g h α β xSeq ySeq x y, sum_neg_distrib]
  exact lemma_multiple_f_ineq_sum_inner K α β xSeq ySeq x y hpk

/-- **Lemma 4.5(iii) (`\label{lemma:MultiplefIneq:sumIneq}`, inner-product form)**: norm-squared
upper bound on the telescoping inner-product sum over `i ∈ Ico p (k + 1)` (`p ≤ k`). -/
theorem lemma_multiple_f_ineq_sum_le_inner [CompleteSpace H₁] [CompleteSpace H₂]
    {p k : ℕ} (hpk : p ≤ k) (hτ : 0 < τ k) :
    -∑ i ∈ Ico p (k + 1),
        (⟪K (xSeq (i + 1) - apmmXBar xSeq α i), ySeq (i + 1) - y⟫_ℝ -
          ⟪K (xSeq (i + 1) - x), ySeq (i + 1) - apmmYBar ySeq β (i + 1)⟫_ℝ) ≤
      ‖xSeq (k + 1) - xSeq k‖ ^ 2 / (2 * (τ k : ℝ)) +
        (‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖ySeq (k + 1) - y‖ ^ 2 +
        ‖K‖ * ∑ i ∈ Ico p (k + 1), ‖xSeq i - shiftPrev xSeq i‖ ^ 2 +
        ‖K‖ * ∑ i ∈ Ico p (k + 1), ‖ySeq i - ySeq (i + 1)‖ ^ 2 +
        (‖K‖ / 2) * ∑ i ∈ Ico p (k + 1),
          ‖(1 - α ((i : ℤ) - 1)) • (ySeq (i + 1) - y)‖ ^ 2 +
        (‖K‖ / 2) * ∑ i ∈ Ico p (k + 1), ‖β i • (xSeq (i + 1) - x)‖ ^ 2 +
        |⟪K (xSeq p - shiftPrev xSeq p), ySeq p - y⟫_ℝ| := by
  rw [lemma_multiple_f_ineq_sum_inner K α β xSeq ySeq x y hpk]
  have h1 : -⟪K (xSeq (k + 1) - xSeq k), ySeq (k + 1) - y⟫_ℝ ≤
      ‖xSeq (k + 1) - xSeq k‖ ^ 2 / (2 * (τ k : ℝ)) +
        (‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖ySeq (k + 1) - y‖ ^ 2 :=
    (neg_le_abs _).trans (cs_ineq_two K τ xSeq ySeq y k hτ)
  have h2 : ⟪K (xSeq p - shiftPrev xSeq p), ySeq p - y⟫_ℝ ≤
      |⟪K (xSeq p - shiftPrev xSeq p), ySeq p - y⟫_ℝ| := le_abs_self _
  have hsum_step : -∑ i ∈ Ico p (k + 1),
        ⟪K (xSeq i - shiftPrev xSeq i), ySeq i - ySeq (i + 1)⟫_ℝ -
      ∑ i ∈ Ico p (k + 1),
        (1 - α ((i : ℤ) - 1)) * ⟪K (xSeq i - shiftPrev xSeq i), ySeq (i + 1) - y⟫_ℝ -
      ∑ i ∈ Ico p (k + 1), β i * ⟪K (xSeq (i + 1) - x), ySeq (i + 1) - ySeq i⟫_ℝ ≤
      ‖K‖ * ∑ i ∈ Ico p (k + 1), ‖xSeq i - shiftPrev xSeq i‖ ^ 2 +
        ‖K‖ * ∑ i ∈ Ico p (k + 1), ‖ySeq i - ySeq (i + 1)‖ ^ 2 +
        (‖K‖ / 2) * ∑ i ∈ Ico p (k + 1),
          ‖(1 - α ((i : ℤ) - 1)) • (ySeq (i + 1) - y)‖ ^ 2 +
        (‖K‖ / 2) * ∑ i ∈ Ico p (k + 1), ‖β i • (xSeq (i + 1) - x)‖ ^ 2 := by
    have hrew : -∑ i ∈ Ico p (k + 1),
          ⟪K (xSeq i - shiftPrev xSeq i), ySeq i - ySeq (i + 1)⟫_ℝ -
        ∑ i ∈ Ico p (k + 1),
          (1 - α ((i : ℤ) - 1)) * ⟪K (xSeq i - shiftPrev xSeq i), ySeq (i + 1) - y⟫_ℝ -
        ∑ i ∈ Ico p (k + 1), β i * ⟪K (xSeq (i + 1) - x), ySeq (i + 1) - ySeq i⟫_ℝ =
        ∑ i ∈ Ico p (k + 1),
          (-⟪K (xSeq i - shiftPrev xSeq i), ySeq i - ySeq (i + 1)⟫_ℝ -
            (1 - α ((i : ℤ) - 1)) * ⟪K (xSeq i - shiftPrev xSeq i), ySeq (i + 1) - y⟫_ℝ -
            β i * ⟪K (xSeq (i + 1) - x), ySeq (i + 1) - ySeq i⟫_ℝ) := by
      simp only [← sum_neg_distrib, ← sum_sub_distrib]
    have hrhs : ‖K‖ * ∑ i ∈ Ico p (k + 1), ‖xSeq i - shiftPrev xSeq i‖ ^ 2 +
          ‖K‖ * ∑ i ∈ Ico p (k + 1), ‖ySeq i - ySeq (i + 1)‖ ^ 2 +
          (‖K‖ / 2) * ∑ i ∈ Ico p (k + 1),
            ‖(1 - α ((i : ℤ) - 1)) • (ySeq (i + 1) - y)‖ ^ 2 +
          (‖K‖ / 2) * ∑ i ∈ Ico p (k + 1), ‖β i • (xSeq (i + 1) - x)‖ ^ 2 =
        ∑ i ∈ Ico p (k + 1),
          (‖K‖ * ‖xSeq i - shiftPrev xSeq i‖ ^ 2 + ‖K‖ * ‖ySeq i - ySeq (i + 1)‖ ^ 2 +
            (‖K‖ / 2) * ‖(1 - α ((i : ℤ) - 1)) • (ySeq (i + 1) - y)‖ ^ 2 +
            (‖K‖ / 2) * ‖β i • (xSeq (i + 1) - x)‖ ^ 2) := by
      simp only [mul_sum, ← sum_add_distrib]
    rw [hrew, hrhs]
    refine sum_le_sum fun i _ ↦ ?_
    have c1 := (neg_le_abs _).trans (cs_ineq_one K xSeq ySeq i)
    have c3 := (neg_le_abs _).trans (cs_ineq_three K α xSeq ySeq y i)
    have c4 := (neg_le_abs _).trans (cs_ineq_four K β xSeq ySeq x i)
    rw [norm_sub_rev (ySeq (i + 1)) (ySeq i)] at c4
    linarith
  linarith

/-- **Lemma 4.5(iii)**: norm-squared upper bound on the
six-term `fBilinear` sum over `i ∈ Ico p (k + 1)` (`p ≤ k`). -/
theorem lemma_multiple_f_ineq_sum_le [CompleteSpace H₁] [CompleteSpace H₂]
    {p k : ℕ} (hpk : p ≤ k) (hτ : 0 < τ k) :
    ∑ i ∈ Ico p (k + 1),
        (fBilinear K g h (xSeq (i + 1)) y - fBilinear K g h (apmmXBar xSeq α i) y +
          fBilinear K g h (apmmXBar xSeq α i) (ySeq (i + 1)) - fBilinear K g h x (ySeq (i + 1)) -
          fBilinear K g h (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) +
          fBilinear K g h x (apmmYBar ySeq β (i + 1))) ≤
      ‖xSeq (k + 1) - xSeq k‖ ^ 2 / (2 * (τ k : ℝ)) +
        (‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖ySeq (k + 1) - y‖ ^ 2 +
        ‖K‖ * ∑ i ∈ Ico p (k + 1), ‖xSeq i - shiftPrev xSeq i‖ ^ 2 +
        ‖K‖ * ∑ i ∈ Ico p (k + 1), ‖ySeq i - ySeq (i + 1)‖ ^ 2 +
        (‖K‖ / 2) * ∑ i ∈ Ico p (k + 1),
          ‖(1 - α ((i : ℤ) - 1)) • (ySeq (i + 1) - y)‖ ^ 2 +
        (‖K‖ / 2) * ∑ i ∈ Ico p (k + 1), ‖β i • (xSeq (i + 1) - x)‖ ^ 2 +
        |⟪K (xSeq p - shiftPrev xSeq p), ySeq p - y⟫_ℝ| := by
  simp_rw [lemma_multiple_f_ineq_step K g h α β xSeq ySeq x y, sum_neg_distrib]
  exact lemma_multiple_f_ineq_sum_le_inner K τ α β xSeq ySeq x y hpk hτ

/-- **Lemma 4.5(iii) (`\label{lemma:MultiplefIneq:sumIneq}`, `p = 0` inner-product form)**:
bound over `i ∈ range (k + 1)` using `x^{-1} = x^0` to drop the `p = 0` boundary term. -/
theorem lemma_multiple_f_ineq_sum_le_zero_inner [CompleteSpace H₁] [CompleteSpace H₂]
    (k : ℕ) (hτ : 0 < τ k) :
    -∑ i ∈ range (k + 1),
        (⟪K (xSeq (i + 1) - apmmXBar xSeq α i), ySeq (i + 1) - y⟫_ℝ -
          ⟪K (xSeq (i + 1) - x), ySeq (i + 1) - apmmYBar ySeq β (i + 1)⟫_ℝ) ≤
      ‖xSeq (k + 1) - xSeq k‖ ^ 2 / (2 * (τ k : ℝ)) +
        (‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖ySeq (k + 1) - y‖ ^ 2 +
        ‖K‖ * ∑ i ∈ range (k + 1), ‖xSeq i - shiftPrev xSeq i‖ ^ 2 +
        ‖K‖ * ∑ i ∈ range (k + 1), ‖ySeq i - ySeq (i + 1)‖ ^ 2 +
        (‖K‖ / 2) * ∑ i ∈ range (k + 1),
          ‖(1 - α ((i : ℤ) - 1)) • (ySeq (i + 1) - y)‖ ^ 2 +
        (‖K‖ / 2) * ∑ i ∈ range (k + 1), ‖β i • (xSeq (i + 1) - x)‖ ^ 2 := by
  have h := lemma_multiple_f_ineq_sum_le_inner K τ α β xSeq ySeq x y (Nat.zero_le k) hτ
  simpa only [Nat.Ico_zero_eq_range, shiftPrev_zero, sub_self, map_zero,
    inner_zero_left, abs_zero, add_zero] using h

/-- **Lemma 4.5(iii) (`\label{lemma:MultiplefIneq:sumIneq}`, `p = 0`)**: bound on the six-term
`fBilinear` sum over `i ∈ range (k + 1)`. -/
theorem lemma_multiple_f_ineq_sum_le_zero [CompleteSpace H₁] [CompleteSpace H₂]
    (k : ℕ) (hτ : 0 < τ k) :
    ∑ i ∈ range (k + 1),
        (fBilinear K g h (xSeq (i + 1)) y - fBilinear K g h (apmmXBar xSeq α i) y +
          fBilinear K g h (apmmXBar xSeq α i) (ySeq (i + 1)) - fBilinear K g h x (ySeq (i + 1)) -
          fBilinear K g h (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) +
          fBilinear K g h x (apmmYBar ySeq β (i + 1))) ≤
      ‖xSeq (k + 1) - xSeq k‖ ^ 2 / (2 * (τ k : ℝ)) +
        (‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖ySeq (k + 1) - y‖ ^ 2 +
        ‖K‖ * ∑ i ∈ range (k + 1), ‖xSeq i - shiftPrev xSeq i‖ ^ 2 +
        ‖K‖ * ∑ i ∈ range (k + 1), ‖ySeq i - ySeq (i + 1)‖ ^ 2 +
        (‖K‖ / 2) * ∑ i ∈ range (k + 1),
          ‖(1 - α ((i : ℤ) - 1)) • (ySeq (i + 1) - y)‖ ^ 2 +
        (‖K‖ / 2) * ∑ i ∈ range (k + 1), ‖β i • (xSeq (i + 1) - x)‖ ^ 2 := by
  simp_rw [lemma_multiple_f_ineq_step K g h α β xSeq ySeq x y, sum_neg_distrib]
  exact lemma_multiple_f_ineq_sum_le_zero_inner K τ α β xSeq ySeq x y k hτ

end MultipleFIneq

/-! ### Corollaries 4.6 and 4.7 -/

section TelescopingCorollaries

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal)
  (τ σ : ℕ → ℝ≥0) (α : ℤ → ℝ) (β : ℕ → ℝ)
  (xSeq : ℕ → H₁) (ySeq : ℕ → H₂) (x : H₁) (y : H₂)

/-- **Corollary 4.6 (`\label{corollary:sumnormsumf}`, inner-product form)**: combined three-point
norm and inner-product telescoping inequality over `i ∈ Ico p (k + 1)` (`p ≤ k`). -/
theorem corollary_sumnormsumf_inner {p k : ℕ} (hpk : p ≤ k) (hτ : 0 < τ k) :
    ∑ i ∈ Ico p (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖x - xSeq i‖ ^ 2 - ‖x - xSeq (i + 1)‖ ^ 2 - ‖xSeq i - xSeq (i + 1)‖ ^ 2) +
      ∑ i ∈ Ico p (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖y - ySeq i‖ ^ 2 - ‖y - ySeq (i + 1)‖ ^ 2 - ‖ySeq i - ySeq (i + 1)‖ ^ 2) -
      ∑ i ∈ Ico p (k + 1),
        (⟪K (xSeq (i + 1) - apmmXBar xSeq α i), ySeq (i + 1) - y⟫_ℝ -
          ⟪K (xSeq (i + 1) - x), ySeq (i + 1) - apmmYBar ySeq β (i + 1)⟫_ℝ) ≤
    (‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖ySeq (k + 1) - y‖ ^ 2 +
      ∑ i ∈ Ico p (k + 1), (1 / (2 * (τ i : ℝ))) * ‖x - xSeq i‖ ^ 2 -
      ∑ i ∈ Ico p (k + 1),
        (1 / (2 * (τ i : ℝ)) - ‖K‖ * β i ^ 2 / 2) * ‖x - xSeq (i + 1)‖ ^ 2 +
      ∑ i ∈ Ico p k, (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
      ∑ i ∈ Ico p (k + 1), (1 / (2 * (σ i : ℝ))) * ‖y - ySeq i‖ ^ 2 -
      ∑ i ∈ Ico p (k + 1),
        (1 / (2 * (σ i : ℝ)) - ‖K‖ / 2 * (1 - α ((i : ℤ) - 1)) ^ 2) * ‖y - ySeq (i + 1)‖ ^ 2 +
      ∑ i ∈ Ico p (k + 1), (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 +
      ‖K‖ * ‖shiftPrev xSeq p - xSeq p‖ ^ 2 +
      |⟪K (xSeq p - shiftPrev xSeq p), ySeq p - y⟫_ℝ| := by
  have hmul := lemma_multiple_f_ineq_sum_le_inner K τ α β xSeq ySeq x y hpk hτ
  have hdx : -∑ i ∈ Ico p (k + 1), (1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
        ‖xSeq (k + 1) - xSeq k‖ ^ 2 / (2 * (τ k : ℝ)) +
        ‖K‖ * ∑ i ∈ Ico p (k + 1), ‖xSeq i - shiftPrev xSeq i‖ ^ 2 =
      ∑ i ∈ Ico p k, (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
        ‖K‖ * ‖shiftPrev xSeq p - xSeq p‖ ^ 2 := by
    rw [sum_Ico_shiftPrev_norm_sq xSeq hpk,
      sum_Ico_split_last (fun i ↦ (1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2) hpk,
      norm_sub_rev (xSeq (k + 1)) (xSeq k), mul_add, mul_sum]
    have hsub : ∑ i ∈ Ico p k, (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 =
        ∑ i ∈ Ico p k, ‖K‖ * ‖xSeq i - xSeq (i + 1)‖ ^ 2 -
          ∑ i ∈ Ico p k, (1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ by ring
    have hlast : ‖xSeq k - xSeq (k + 1)‖ ^ 2 / (2 * (τ k : ℝ)) =
        (1 / (2 * (τ k : ℝ))) * ‖xSeq k - xSeq (k + 1)‖ ^ 2 := by ring
    linarith
  have hdy : -∑ i ∈ Ico p (k + 1), (1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 +
        ‖K‖ * ∑ i ∈ Ico p (k + 1), ‖ySeq i - ySeq (i + 1)‖ ^ 2 =
      ∑ i ∈ Ico p (k + 1), (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 := by
    rw [mul_sum, ← sub_eq_neg_add, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have hxb : ∑ i ∈ Ico p (k + 1),
        (1 / (2 * (τ i : ℝ)) - ‖K‖ * β i ^ 2 / 2) * ‖x - xSeq (i + 1)‖ ^ 2 =
      ∑ i ∈ Ico p (k + 1), (1 / (2 * (τ i : ℝ))) * ‖x - xSeq (i + 1)‖ ^ 2 -
        (‖K‖ / 2) * ∑ i ∈ Ico p (k + 1), ‖β i • (xSeq (i + 1) - x)‖ ^ 2 := by
    simp_rw [norm_smul_sub_sq, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have hya : ∑ i ∈ Ico p (k + 1),
        (1 / (2 * (σ i : ℝ)) - ‖K‖ / 2 * (1 - α ((i : ℤ) - 1)) ^ 2) * ‖y - ySeq (i + 1)‖ ^ 2 =
      ∑ i ∈ Ico p (k + 1), (1 / (2 * (σ i : ℝ))) * ‖y - ySeq (i + 1)‖ ^ 2 -
        (‖K‖ / 2) * ∑ i ∈ Ico p (k + 1),
          ‖(1 - α ((i : ℤ) - 1)) • (ySeq (i + 1) - y)‖ ^ 2 := by
    simp_rw [norm_smul_sub_sq, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  simp only [mul_sub, sum_sub_distrib] at hmul ⊢
  linarith

/-- **Corollary 4.6**: combined three-point norm and six-term
`fBilinear` sum inequality over `i ∈ Ico p (k + 1)` (`p ≤ k`). -/
theorem corollary_sumnormsumf {p k : ℕ} (hpk : p ≤ k) (hτ : 0 < τ k) :
    ∑ i ∈ Ico p (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖x - xSeq i‖ ^ 2 - ‖x - xSeq (i + 1)‖ ^ 2 - ‖xSeq i - xSeq (i + 1)‖ ^ 2) +
      ∑ i ∈ Ico p (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖y - ySeq i‖ ^ 2 - ‖y - ySeq (i + 1)‖ ^ 2 - ‖ySeq i - ySeq (i + 1)‖ ^ 2) +
      ∑ i ∈ Ico p (k + 1),
        (fBilinear K g h (xSeq (i + 1)) y - fBilinear K g h (apmmXBar xSeq α i) y +
          fBilinear K g h (apmmXBar xSeq α i) (ySeq (i + 1)) - fBilinear K g h x (ySeq (i + 1)) -
          fBilinear K g h (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) +
          fBilinear K g h x (apmmYBar ySeq β (i + 1))) ≤
    (‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖ySeq (k + 1) - y‖ ^ 2 +
      ∑ i ∈ Ico p (k + 1), (1 / (2 * (τ i : ℝ))) * ‖x - xSeq i‖ ^ 2 -
      ∑ i ∈ Ico p (k + 1),
        (1 / (2 * (τ i : ℝ)) - ‖K‖ * β i ^ 2 / 2) * ‖x - xSeq (i + 1)‖ ^ 2 +
      ∑ i ∈ Ico p k, (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
      ∑ i ∈ Ico p (k + 1), (1 / (2 * (σ i : ℝ))) * ‖y - ySeq i‖ ^ 2 -
      ∑ i ∈ Ico p (k + 1),
        (1 / (2 * (σ i : ℝ)) - ‖K‖ / 2 * (1 - α ((i : ℤ) - 1)) ^ 2) * ‖y - ySeq (i + 1)‖ ^ 2 +
      ∑ i ∈ Ico p (k + 1), (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 +
      ‖K‖ * ‖shiftPrev xSeq p - xSeq p‖ ^ 2 +
      |⟪K (xSeq p - shiftPrev xSeq p), ySeq p - y⟫_ℝ| := by
  simp_rw [lemma_multiple_f_ineq_step K g h α β xSeq ySeq x y, sum_neg_distrib, ← sub_eq_add_neg]
  exact corollary_sumnormsumf_inner K τ σ α β xSeq ySeq x y hpk hτ

/-- **Corollary 4.7 (`\label{corollary:betaialphai-1Ineq}`, inner-product form)**: telescoping
bound under the step-size relations `‖K‖ β_i^2 = 1/τ_i - 1/τ_{i+1}` and
`‖K‖ (1 - α_{i-1})^2 = 1/σ_i - 1/σ_{i+1}`. -/
theorem corollary_betaialphai_1_ineq_inner
    (hbeta : ∀ i : ℕ, ‖K‖ * β i ^ 2 = 1 / (τ i : ℝ) - 1 / (τ (i + 1) : ℝ))
    (halpha : ∀ i : ℕ, ‖K‖ * (1 - α ((i : ℤ) - 1)) ^ 2 = 1 / (σ i : ℝ) - 1 / (σ (i + 1) : ℝ))
    {p k : ℕ} (hpk : p ≤ k) (hτ : 0 < τ k) :
    ∑ i ∈ Ico p (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖x - xSeq i‖ ^ 2 - ‖x - xSeq (i + 1)‖ ^ 2 - ‖xSeq i - xSeq (i + 1)‖ ^ 2) +
      ∑ i ∈ Ico p (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖y - ySeq i‖ ^ 2 - ‖y - ySeq (i + 1)‖ ^ 2 - ‖ySeq i - ySeq (i + 1)‖ ^ 2) -
      ∑ i ∈ Ico p (k + 1),
        (⟪K (xSeq (i + 1) - apmmXBar xSeq α i), ySeq (i + 1) - y⟫_ℝ -
          ⟪K (xSeq (i + 1) - x), ySeq (i + 1) - apmmYBar ySeq β (i + 1)⟫_ℝ) ≤
    (1 / (2 * (τ p : ℝ))) * ‖x - xSeq p‖ ^ 2 -
      (1 / (2 * (τ (k + 1) : ℝ))) * ‖x - xSeq (k + 1)‖ ^ 2 +
      (1 / (2 * (σ p : ℝ))) * ‖y - ySeq p‖ ^ 2 -
      (1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖y - ySeq (k + 1)‖ ^ 2 +
      ∑ i ∈ Ico p k, (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
      ∑ i ∈ Ico p (k + 1), (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 +
      ‖K‖ * ‖shiftPrev xSeq p - xSeq p‖ ^ 2 +
      |⟪K (xSeq p - shiftPrev xSeq p), ySeq p - y⟫_ℝ| := by
  have hcor := corollary_sumnormsumf_inner K τ σ α β xSeq ySeq x y hpk hτ
  have htx : ∑ i ∈ Ico p (k + 1), (1 / (2 * (τ i : ℝ))) * ‖x - xSeq i‖ ^ 2 -
        ∑ i ∈ Ico p (k + 1),
          (1 / (2 * (τ i : ℝ)) - ‖K‖ * β i ^ 2 / 2) * ‖x - xSeq (i + 1)‖ ^ 2 =
      (1 / (2 * (τ p : ℝ))) * ‖x - xSeq p‖ ^ 2 -
        (1 / (2 * (τ (k + 1) : ℝ))) * ‖x - xSeq (k + 1)‖ ^ 2 := by
    have hcoeff : ∀ i : ℕ, 1 / (2 * (τ i : ℝ)) - ‖K‖ * β i ^ 2 / 2 =
        1 / (2 * (τ (i + 1) : ℝ)) := fun i ↦ by
      have hi := hbeta i
      have h1 : 1 / (2 * (τ i : ℝ)) = (1 / (τ i : ℝ)) / 2 := by ring
      have h2 : 1 / (2 * (τ (i + 1) : ℝ)) = (1 / (τ (i + 1) : ℝ)) / 2 := by ring
      linarith
    simp_rw [hcoeff, ← sum_sub_distrib]
    exact sum_Ico_telescope_down (fun i ↦ (1 / (2 * (τ i : ℝ))) * ‖x - xSeq i‖ ^ 2) hpk
  have hty : ∑ i ∈ Ico p (k + 1), (1 / (2 * (σ i : ℝ))) * ‖y - ySeq i‖ ^ 2 -
        ∑ i ∈ Ico p (k + 1),
          (1 / (2 * (σ i : ℝ)) - ‖K‖ / 2 * (1 - α ((i : ℤ) - 1)) ^ 2) * ‖y - ySeq (i + 1)‖ ^ 2 =
      (1 / (2 * (σ p : ℝ))) * ‖y - ySeq p‖ ^ 2 -
        (1 / (2 * (σ (k + 1) : ℝ))) * ‖y - ySeq (k + 1)‖ ^ 2 := by
    have hcoeff : ∀ i : ℕ, 1 / (2 * (σ i : ℝ)) - ‖K‖ / 2 * (1 - α ((i : ℤ) - 1)) ^ 2 =
        1 / (2 * (σ (i + 1) : ℝ)) := fun i ↦ by
      have hi := halpha i
      have h1 : 1 / (2 * (σ i : ℝ)) = (1 / (σ i : ℝ)) / 2 := by ring
      have h2 : 1 / (2 * (σ (i + 1) : ℝ)) = (1 / (σ (i + 1) : ℝ)) / 2 := by ring
      linarith
    simp_rw [hcoeff, ← sum_sub_distrib]
    exact sum_Ico_telescope_down (fun i ↦ (1 / (2 * (σ i : ℝ))) * ‖y - ySeq i‖ ^ 2) hpk
  have hyk : (‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖ySeq (k + 1) - y‖ ^ 2 -
        (1 / (2 * (σ (k + 1) : ℝ))) * ‖y - ySeq (k + 1)‖ ^ 2 =
      -(1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖y - ySeq (k + 1)‖ ^ 2 := by
    rw [norm_sub_rev (ySeq (k + 1)) y]; ring
  linarith

/-- **Corollary 4.7**: telescoping bound for `fBilinear`
over `i ∈ Ico p (k + 1)` (`p ≤ k`). -/
theorem corollary_betaialphai_1_ineq
    (hbeta : ∀ i : ℕ, ‖K‖ * β i ^ 2 = 1 / (τ i : ℝ) - 1 / (τ (i + 1) : ℝ))
    (halpha : ∀ i : ℕ, ‖K‖ * (1 - α ((i : ℤ) - 1)) ^ 2 = 1 / (σ i : ℝ) - 1 / (σ (i + 1) : ℝ))
    {p k : ℕ} (hpk : p ≤ k) (hτ : 0 < τ k) :
    ∑ i ∈ Ico p (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖x - xSeq i‖ ^ 2 - ‖x - xSeq (i + 1)‖ ^ 2 - ‖xSeq i - xSeq (i + 1)‖ ^ 2) +
      ∑ i ∈ Ico p (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖y - ySeq i‖ ^ 2 - ‖y - ySeq (i + 1)‖ ^ 2 - ‖ySeq i - ySeq (i + 1)‖ ^ 2) +
      ∑ i ∈ Ico p (k + 1),
        (fBilinear K g h (xSeq (i + 1)) y - fBilinear K g h (apmmXBar xSeq α i) y +
          fBilinear K g h (apmmXBar xSeq α i) (ySeq (i + 1)) - fBilinear K g h x (ySeq (i + 1)) -
          fBilinear K g h (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) +
          fBilinear K g h x (apmmYBar ySeq β (i + 1))) ≤
    (1 / (2 * (τ p : ℝ))) * ‖x - xSeq p‖ ^ 2 -
      (1 / (2 * (τ (k + 1) : ℝ))) * ‖x - xSeq (k + 1)‖ ^ 2 +
      (1 / (2 * (σ p : ℝ))) * ‖y - ySeq p‖ ^ 2 -
      (1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖y - ySeq (k + 1)‖ ^ 2 +
      ∑ i ∈ Ico p k, (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
      ∑ i ∈ Ico p (k + 1), (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 +
      ‖K‖ * ‖shiftPrev xSeq p - xSeq p‖ ^ 2 +
      |⟪K (xSeq p - shiftPrev xSeq p), ySeq p - y⟫_ℝ| := by
  simp_rw [lemma_multiple_f_ineq_step K g h α β xSeq ySeq x y, sum_neg_distrib, ← sub_eq_add_neg]
  exact corollary_betaialphai_1_ineq_inner K τ σ α β xSeq ySeq x y hbeta halpha hpk hτ

/-- **Corollary 4.7 (`\label{corollary:betaialphai-1Ineq}`, `p = 0` inner-product form)**:
telescoping bound over `i ∈ range (k + 1)` with `x^{-1} = x^0`. -/
theorem corollary_betaialphai_1_ineq_zero_inner
    (hbeta : ∀ i : ℕ, ‖K‖ * β i ^ 2 = 1 / (τ i : ℝ) - 1 / (τ (i + 1) : ℝ))
    (halpha : ∀ i : ℕ, ‖K‖ * (1 - α ((i : ℤ) - 1)) ^ 2 = 1 / (σ i : ℝ) - 1 / (σ (i + 1) : ℝ))
    (k : ℕ) (hτ : 0 < τ k) :
    ∑ i ∈ range (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖x - xSeq i‖ ^ 2 - ‖x - xSeq (i + 1)‖ ^ 2 - ‖xSeq i - xSeq (i + 1)‖ ^ 2) +
      ∑ i ∈ range (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖y - ySeq i‖ ^ 2 - ‖y - ySeq (i + 1)‖ ^ 2 - ‖ySeq i - ySeq (i + 1)‖ ^ 2) -
      ∑ i ∈ range (k + 1),
        (⟪K (xSeq (i + 1) - apmmXBar xSeq α i), ySeq (i + 1) - y⟫_ℝ -
          ⟪K (xSeq (i + 1) - x), ySeq (i + 1) - apmmYBar ySeq β (i + 1)⟫_ℝ) ≤
    (1 / (2 * (τ 0 : ℝ))) * ‖x - xSeq 0‖ ^ 2 -
      (1 / (2 * (τ (k + 1) : ℝ))) * ‖x - xSeq (k + 1)‖ ^ 2 +
      (1 / (2 * (σ 0 : ℝ))) * ‖y - ySeq 0‖ ^ 2 -
      (1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖y - ySeq (k + 1)‖ ^ 2 +
      ∑ i ∈ range k, (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
      ∑ i ∈ range (k + 1), (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 := by
  have h := corollary_betaialphai_1_ineq_inner K τ σ α β xSeq ySeq x y
    hbeta halpha (Nat.zero_le k) hτ
  simpa only [Nat.Ico_zero_eq_range, shiftPrev_zero, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, map_zero,
    inner_zero_left, abs_zero, add_zero] using h

/-- **Corollary 4.7 (`\label{corollary:betaialphai-1Ineq}`, `p = 0`)**: telescoping bound for
`fBilinear` over `i ∈ range (k + 1)`. -/
theorem corollary_betaialphai_1_ineq_zero
    (hbeta : ∀ i : ℕ, ‖K‖ * β i ^ 2 = 1 / (τ i : ℝ) - 1 / (τ (i + 1) : ℝ))
    (halpha : ∀ i : ℕ, ‖K‖ * (1 - α ((i : ℤ) - 1)) ^ 2 = 1 / (σ i : ℝ) - 1 / (σ (i + 1) : ℝ))
    (k : ℕ) (hτ : 0 < τ k) :
    ∑ i ∈ range (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖x - xSeq i‖ ^ 2 - ‖x - xSeq (i + 1)‖ ^ 2 - ‖xSeq i - xSeq (i + 1)‖ ^ 2) +
      ∑ i ∈ range (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖y - ySeq i‖ ^ 2 - ‖y - ySeq (i + 1)‖ ^ 2 - ‖ySeq i - ySeq (i + 1)‖ ^ 2) +
      ∑ i ∈ range (k + 1),
        (fBilinear K g h (xSeq (i + 1)) y - fBilinear K g h (apmmXBar xSeq α i) y +
          fBilinear K g h (apmmXBar xSeq α i) (ySeq (i + 1)) - fBilinear K g h x (ySeq (i + 1)) -
          fBilinear K g h (xSeq (i + 1)) (apmmYBar ySeq β (i + 1)) +
          fBilinear K g h x (apmmYBar ySeq β (i + 1))) ≤
    (1 / (2 * (τ 0 : ℝ))) * ‖x - xSeq 0‖ ^ 2 -
      (1 / (2 * (τ (k + 1) : ℝ))) * ‖x - xSeq (k + 1)‖ ^ 2 +
      (1 / (2 * (σ 0 : ℝ))) * ‖y - ySeq 0‖ ^ 2 -
      (1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖y - ySeq (k + 1)‖ ^ 2 +
      ∑ i ∈ range k, (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
      ∑ i ∈ range (k + 1), (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 := by
  simp_rw [lemma_multiple_f_ineq_step K g h α β xSeq ySeq x y, sum_neg_distrib, ← sub_eq_add_neg]
  exact corollary_betaialphai_1_ineq_zero_inner K τ σ α β xSeq ySeq x y hbeta halpha k hτ

end TelescopingCorollaries

/-! ### Corollary 4.8 and Lemma 4.9 -/

section StepBridgesAndJensen

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Bridge from the dual variational inequality to the
single-step `fBilinear` norm inequality at `y`. -/
theorem step_y_of_variational (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal)
    (σ : ℕ → ℝ≥0) (α : ℤ → ℝ) (xSeq : ℕ → H₁) (ySeq : ℕ → H₂) (y : H₂) (i : ℕ)
    (hvar : (1 / (2 * (σ i : ℝ))) *
        (‖ySeq i - ySeq (i + 1)‖ ^ 2 + ‖y - ySeq (i + 1)‖ ^ 2 - ‖y - ySeq i‖ ^ 2) +
      ⟪K (apmmXBar xSeq α i), y - ySeq (i + 1)⟫_ℝ +
      (h (ySeq (i + 1))).toReal - (h y).toReal ≤ 0) :
    (1 / (2 * (σ i : ℝ))) *
        (‖ySeq i - ySeq (i + 1)‖ ^ 2 + ‖y - ySeq (i + 1)‖ ^ 2 - ‖y - ySeq i‖ ^ 2) +
      fBilinear K g h (xSeq (i + 1)) y - fBilinear K g h (xSeq (i + 1)) (ySeq (i + 1)) +
      ⟪K (xSeq (i + 1) - apmmXBar xSeq α i), ySeq (i + 1) - y⟫_ℝ ≤ 0 := by
  have hid : fBilinear K g h (xSeq (i + 1)) y - fBilinear K g h (xSeq (i + 1)) (ySeq (i + 1)) +
      ⟪K (xSeq (i + 1) - apmmXBar xSeq α i), ySeq (i + 1) - y⟫_ℝ =
      ⟪K (apmmXBar xSeq α i), y - ySeq (i + 1)⟫_ℝ +
      (h (ySeq (i + 1))).toReal - (h y).toReal := by
    simp only [fBilinear_apply, map_sub, inner_sub_left, inner_sub_right]
    ring
  linarith

/-- Bridge from the primal variational inequality to the
single-step `fBilinear` norm inequality at `x`. -/
theorem step_x_of_variational (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal)
    (τ : ℕ → ℝ≥0) (β : ℕ → ℝ) (xSeq : ℕ → H₁) (ySeq : ℕ → H₂) (x : H₁) (i : ℕ)
    (hvar : (1 / (2 * (τ i : ℝ))) *
        (‖xSeq i - xSeq (i + 1)‖ ^ 2 + ‖x - xSeq (i + 1)‖ ^ 2 - ‖x - xSeq i‖ ^ 2) +
      ⟪K (xSeq (i + 1) - x), apmmYBar ySeq β (i + 1)⟫_ℝ +
      (g (xSeq (i + 1))).toReal - (g x).toReal ≤ 0) :
    (1 / (2 * (τ i : ℝ))) *
        (‖xSeq i - xSeq (i + 1)‖ ^ 2 + ‖x - xSeq (i + 1)‖ ^ 2 - ‖x - xSeq i‖ ^ 2) +
      fBilinear K g h (xSeq (i + 1)) (ySeq (i + 1)) - fBilinear K g h x (ySeq (i + 1)) -
      ⟪K (xSeq (i + 1) - x), ySeq (i + 1) - apmmYBar ySeq β (i + 1)⟫_ℝ ≤ 0 := by
  have hid : fBilinear K g h (xSeq (i + 1)) (ySeq (i + 1)) - fBilinear K g h x (ySeq (i + 1)) -
      ⟪K (xSeq (i + 1) - x), ySeq (i + 1) - apmmYBar ySeq β (i + 1)⟫_ℝ =
      ⟪K (xSeq (i + 1) - x), apmmYBar ySeq β (i + 1)⟫_ℝ +
      (g (xSeq (i + 1))).toReal - (g x).toReal := by
    simp only [fBilinear_apply, map_sub, inner_sub_left, inner_sub_right]
    ring
  linarith

/-- Jensen inequality for `fBilinear` at the Cesàro averages
`(apmmAvg xSeq k, apmmAvg ySeq k)`. -/
theorem fBilinear_apmmAvg_sub_le (K : H₁ →L[ℝ] H₂) {g : H₁ → EReal} {h : H₂ → EReal}
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hh_bot : ∀ w, h w ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}
    (hg_dom : ∀ i, g (xSeq (i + 1)) ≠ ⊤) (hh_dom : ∀ i, h (ySeq (i + 1)) ≠ ⊤)
    (k : ℕ) (x : H₁) (y : H₂) :
    fBilinear K g h (apmmAvg xSeq k) y - fBilinear K g h x (apmmAvg ySeq k) ≤
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1),
        (fBilinear K g h (xSeq (i + 1)) y - fBilinear K g h x (ySeq (i + 1))) := by
  have hg_toReal := TauCeti.convexOn_toReal hg_conv hg_bot
  have hh_toReal := TauCeti.convexOn_toReal hh_conv hh_bot
  have hgx : (g (apmmAvg xSeq k)).toReal ≤
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (g (xSeq (i + 1))).toReal := by
    have hjen := hg_toReal.map_sum_le (t := range (k + 1)) (w := fun _ ↦ ((k : ℝ) + 1)⁻¹)
      (p := fun i ↦ xSeq (i + 1)) (fun _ _ ↦ by positivity) (inv_succ_sum_one k)
      (fun i _ ↦ hg_dom i)
    simp only [smul_eq_mul] at hjen
    rw [← smul_sum, ← mul_sum] at hjen
    simpa only [apmmAvg_apply] using hjen
  have hhy : (h (apmmAvg ySeq k)).toReal ≤
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (h (ySeq (i + 1))).toReal := by
    have hjen := hh_toReal.map_sum_le (t := range (k + 1)) (w := fun _ ↦ ((k : ℝ) + 1)⁻¹)
      (p := fun i ↦ ySeq (i + 1)) (fun _ _ ↦ by positivity) (inv_succ_sum_one k)
      (fun i _ ↦ hh_dom i)
    simp only [smul_eq_mul] at hjen
    rw [← smul_sum, ← mul_sum] at hjen
    simpa only [apmmAvg_apply] using hjen
  have hKx : ⟪K (apmmAvg xSeq k), y⟫_ℝ =
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), ⟪K (xSeq (i + 1)), y⟫_ℝ := by
    rw [apmmAvg_apply, map_smul, map_sum, inner_smul_left, sum_inner]
    simp only [RCLike.conj_to_real]
  have hKy : ⟪K x, apmmAvg ySeq k⟫_ℝ =
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), ⟪K x, ySeq (i + 1)⟫_ℝ := by
    rw [apmmAvg_apply, inner_smul_right, inner_sum]
  have hsum_eq : ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1),
        (fBilinear K g h (xSeq (i + 1)) y - fBilinear K g h x (ySeq (i + 1))) =
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), ⟪K (xSeq (i + 1)), y⟫_ℝ +
        ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (g (xSeq (i + 1))).toReal - (h y).toReal -
        (((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), ⟪K x, ySeq (i + 1)⟫_ℝ +
          (g x).toReal - ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), (h (ySeq (i + 1))).toReal) := by
    have hinv : ((k : ℝ) + 1)⁻¹ * ((k : ℝ) + 1) = 1 := inv_mul_cancel₀ (by positivity)
    have hsplit : ∑ i ∈ range (k + 1),
          (fBilinear K g h (xSeq (i + 1)) y - fBilinear K g h x (ySeq (i + 1))) =
        ∑ i ∈ range (k + 1), ⟪K (xSeq (i + 1)), y⟫_ℝ +
          ∑ i ∈ range (k + 1), (g (xSeq (i + 1))).toReal - ((k : ℝ) + 1) * (h y).toReal -
          ∑ i ∈ range (k + 1), ⟪K x, ySeq (i + 1)⟫_ℝ - ((k : ℝ) + 1) * (g x).toReal +
          ∑ i ∈ range (k + 1), (h (ySeq (i + 1))).toReal := by
      simp only [fBilinear_apply, sum_add_distrib, sum_sub_distrib,
        sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    rw [hsplit]
    linear_combination -(h y).toReal * hinv - (g x).toReal * hinv
  rw [fBilinear_apply, fBilinear_apply]
  linarith

end StepBridgesAndJensen

section StepNormBounds

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal)
  (X : Set H₁) (Y : Set H₂) (τ σ : ℕ → ℝ≥0) (α : ℤ → ℝ) (β : ℕ → ℝ)
  (xSeq : ℕ → H₁) (ySeq : ℕ → H₂)
  (hstep_y : ∀ i, ∀ y ∈ Y, h y ≠ ⊤ →
    (1 / (2 * (σ i : ℝ))) *
      (‖ySeq i - ySeq (i + 1)‖ ^ 2 + ‖y - ySeq (i + 1)‖ ^ 2 - ‖y - ySeq i‖ ^ 2) +
    fBilinear K g h (xSeq (i + 1)) y - fBilinear K g h (xSeq (i + 1)) (ySeq (i + 1)) +
    ⟪K (xSeq (i + 1) - apmmXBar xSeq α i), ySeq (i + 1) - y⟫_ℝ ≤ 0)
  (hstep_x : ∀ i, ∀ x ∈ X, g x ≠ ⊤ →
    (1 / (2 * (τ i : ℝ))) *
      (‖xSeq i - xSeq (i + 1)‖ ^ 2 + ‖x - xSeq (i + 1)‖ ^ 2 - ‖x - xSeq i‖ ^ 2) +
    fBilinear K g h (xSeq (i + 1)) (ySeq (i + 1)) - fBilinear K g h x (ySeq (i + 1)) -
    ⟪K (xSeq (i + 1) - x), ySeq (i + 1) - apmmYBar ySeq β (i + 1)⟫_ℝ ≤ 0)
  (hbeta : ∀ i : ℕ, ‖K‖ * β i ^ 2 = 1 / (τ i : ℝ) - 1 / (τ (i + 1) : ℝ))
  (halpha : ∀ i : ℕ, ‖K‖ * (1 - α ((i : ℤ) - 1)) ^ 2 = 1 / (σ i : ℝ) - 1 / (σ (i + 1) : ℝ))

include K g h X Y τ σ α β xSeq ySeq hstep_y hstep_x hbeta halpha

/-- **Corollary 4.8**: combined sum bound over `i ∈ Ico p (k + 1)`
(`p ≤ k`) from single-step bilinear norm bounds. -/
theorem corollary_ineqxy_of_norm_le
    {x : H₁} {y : H₂} (hx : x ∈ X) (hgx : g x ≠ ⊤) (hy : y ∈ Y) (hhy : h y ≠ ⊤)
    {p k : ℕ} (hpk : p ≤ k) (hτ : 0 < τ k) :
    ∑ i ∈ Ico p (k + 1),
        (fBilinear K g h (xSeq (i + 1)) y - fBilinear K g h x (ySeq (i + 1))) +
      (1 / (2 * (τ (k + 1) : ℝ))) * ‖x - xSeq (k + 1)‖ ^ 2 +
      (1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖y - ySeq (k + 1)‖ ^ 2 -
      ∑ i ∈ Ico p k, (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 -
      ∑ i ∈ Ico p (k + 1), (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 -
      ‖K‖ * ‖shiftPrev xSeq p - xSeq p‖ ^ 2 -
      |⟪K (xSeq p - shiftPrev xSeq p), ySeq p - y⟫_ℝ| ≤
    (1 / (2 * (τ p : ℝ))) * ‖x - xSeq p‖ ^ 2 + (1 / (2 * (σ p : ℝ))) * ‖y - ySeq p‖ ^ 2 := by
  have hsum : ∑ i ∈ Ico p (k + 1),
      (fBilinear K g h (xSeq (i + 1)) y - fBilinear K g h x (ySeq (i + 1))) ≤
      ∑ i ∈ Ico p (k + 1), (1 / (2 * (τ i : ℝ))) *
        (‖x - xSeq i‖ ^ 2 - ‖x - xSeq (i + 1)‖ ^ 2 - ‖xSeq i - xSeq (i + 1)‖ ^ 2) +
      ∑ i ∈ Ico p (k + 1), (1 / (2 * (σ i : ℝ))) *
        (‖y - ySeq i‖ ^ 2 - ‖y - ySeq (i + 1)‖ ^ 2 - ‖ySeq i - ySeq (i + 1)‖ ^ 2) -
      ∑ i ∈ Ico p (k + 1),
        (⟪K (xSeq (i + 1) - apmmXBar xSeq α i), ySeq (i + 1) - y⟫_ℝ -
          ⟪K (xSeq (i + 1) - x), ySeq (i + 1) - apmmYBar ySeq β (i + 1)⟫_ℝ) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_le_sum fun i _ ↦ by
      have hyi := hstep_y i y hy hhy
      have hxi := hstep_x i x hx hgx
      linarith
  have hcor := corollary_betaialphai_1_ineq_inner K τ σ α β xSeq ySeq x y hbeta halpha hpk hτ
  linarith

/-- **Corollary 4.8 (`\label{corollary:Ineqxy}`, `p = 0`)**: combined sum bound over
`i ∈ range (k + 1)` with `x^{-1} = x^0`. -/
theorem corollary_ineqxy_zero_of_norm_le
    {x : H₁} {y : H₂} (hx : x ∈ X) (hgx : g x ≠ ⊤) (hy : y ∈ Y) (hhy : h y ≠ ⊤)
    (k : ℕ) (hτ : 0 < τ k) :
    ∑ i ∈ range (k + 1),
        (fBilinear K g h (xSeq (i + 1)) y - fBilinear K g h x (ySeq (i + 1))) +
      (1 / (2 * (τ (k + 1) : ℝ))) * ‖x - xSeq (k + 1)‖ ^ 2 +
      (1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖y - ySeq (k + 1)‖ ^ 2 -
      ∑ i ∈ range k, (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 -
      ∑ i ∈ range (k + 1), (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 ≤
    (1 / (2 * (τ 0 : ℝ))) * ‖x - xSeq 0‖ ^ 2 + (1 / (2 * (σ 0 : ℝ))) * ‖y - ySeq 0‖ ^ 2 := by
  have h := corollary_ineqxy_of_norm_le K g h X Y τ σ α β xSeq ySeq
    hstep_y hstep_x hbeta halpha hx hgx hy hhy (Nat.zero_le k) hτ
  simpa only [Nat.Ico_zero_eq_range, shiftPrev_zero, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, map_zero,
    inner_zero_left, abs_zero, sub_zero] using h

/-- **Saddle-point specialization of Corollary 4.8**:
Fejér-type energy inequality at a bilinear saddle point `(xStar, yStar)`. -/
theorem corollary_ineqxy_saddle_zero_of_norm_le
    (hx_dom : ∀ i, xSeq (i + 1) ∈ X ∧ g (xSeq (i + 1)) ≠ ⊤)
    (hy_dom : ∀ i, ySeq (i + 1) ∈ Y ∧ h (ySeq (i + 1)) ≠ ⊤)
    {xStar : H₁} {yStar : H₂} (hsad : IsBilinearSaddlePoint K g h X Y xStar yStar)
    (k : ℕ) (hτ : 0 < τ k) :
    (1 / (2 * (τ (k + 1) : ℝ))) * ‖xStar - xSeq (k + 1)‖ ^ 2 +
      (1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖yStar - ySeq (k + 1)‖ ^ 2 +
      ∑ i ∈ range k, (1 / (2 * (τ i : ℝ)) - ‖K‖) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
      ∑ i ∈ range (k + 1), (1 / (2 * (σ i : ℝ)) - ‖K‖) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 ≤
    (1 / (2 * (τ 0 : ℝ))) * ‖xStar - xSeq 0‖ ^ 2 +
      (1 / (2 * (σ 0 : ℝ))) * ‖yStar - ySeq 0‖ ^ 2 := by
  obtain ⟨hxS, hyS, hgS, _, hhS, _, hineq⟩ := isBilinearSaddlePoint_iff.mp hsad
  have hcor := corollary_ineqxy_zero_of_norm_le K g h X Y τ σ α β xSeq ySeq
    hstep_y hstep_x hbeta halpha hxS hgS hyS hhS k hτ
  have hsum_nn : 0 ≤ ∑ i ∈ range (k + 1),
      (fBilinear K g h (xSeq (i + 1)) yStar - fBilinear K g h xStar (ySeq (i + 1))) := by
    refine sum_nonneg fun i _ ↦ ?_
    have hsp := hineq (xSeq (i + 1)) (hx_dom i).1 (hx_dom i).2
      (ySeq (i + 1)) (hy_dom i).1 (hy_dom i).2
    linarith
  have hnx : -∑ i ∈ range k, (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 =
      ∑ i ∈ range k, (1 / (2 * (τ i : ℝ)) - ‖K‖) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ ↦ by ring
  have hny : -∑ i ∈ range (k + 1), (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 =
      ∑ i ∈ range (k + 1), (1 / (2 * (σ i : ℝ)) - ‖K‖) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ ↦ by ring
  linarith

/-- **Lemma 4.9**: upper bound on `f(x̂_k, y) - f(x, ŷ_k)` for
`x ∈ X ∩ dom g` and `y ∈ Y ∩ dom h` from single-step bilinear norm bounds. -/
theorem lemma_f_sub_f_bounded_of_norm_le
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hh_bot : ∀ w, h w ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hg_dom : ∀ i, g (xSeq (i + 1)) ≠ ⊤) (hh_dom : ∀ i, h (ySeq (i + 1)) ≠ ⊤)
    {x : H₁} {y : H₂} (hx : x ∈ X) (hgx : g x ≠ ⊤) (hy : y ∈ Y) (hhy : h y ≠ ⊤)
    (k : ℕ) (hτ : 0 < τ k) :
    fBilinear K g h (apmmAvg xSeq k) y - fBilinear K g h x (apmmAvg ySeq k) ≤
      (1 / (2 * ((k : ℝ) + 1))) *
        (‖x - xSeq 0‖ ^ 2 / (τ 0 : ℝ) - ‖x - xSeq (k + 1)‖ ^ 2 / (τ (k + 1) : ℝ) +
          ‖y - ySeq 0‖ ^ 2 / (σ 0 : ℝ)) -
      (1 / ((k : ℝ) + 1)) *
        (1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖y - ySeq (k + 1)‖ ^ 2 +
      (1 / ((k : ℝ) + 1)) * ∑ i ∈ range k,
        (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
      (1 / ((k : ℝ) + 1)) * ∑ i ∈ range (k + 1),
        (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 := by
  have hjen := fBilinear_apmmAvg_sub_le K hg_bot hg_conv hh_bot hh_conv hg_dom hh_dom k x y
  have hsum : ∑ i ∈ range (k + 1),
      (fBilinear K g h (xSeq (i + 1)) y - fBilinear K g h x (ySeq (i + 1))) ≤
      (1 / (2 * (τ 0 : ℝ))) * ‖x - xSeq 0‖ ^ 2 -
        (1 / (2 * (τ (k + 1) : ℝ))) * ‖x - xSeq (k + 1)‖ ^ 2 +
        (1 / (2 * (σ 0 : ℝ))) * ‖y - ySeq 0‖ ^ 2 -
        (1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖y - ySeq (k + 1)‖ ^ 2 +
        ∑ i ∈ range k, (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
        ∑ i ∈ range (k + 1), (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 := by
    have hcor := corollary_ineqxy_zero_of_norm_le K g h X Y τ σ α β xSeq ySeq
      hstep_y hstep_x hbeta halpha hx hgx hy hhy k hτ
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ by positivity)
  have hrhs : ((k : ℝ) + 1)⁻¹ *
      ((1 / (2 * (τ 0 : ℝ))) * ‖x - xSeq 0‖ ^ 2 -
        (1 / (2 * (τ (k + 1) : ℝ))) * ‖x - xSeq (k + 1)‖ ^ 2 +
        (1 / (2 * (σ 0 : ℝ))) * ‖y - ySeq 0‖ ^ 2 -
        (1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖y - ySeq (k + 1)‖ ^ 2 +
        ∑ i ∈ range k, (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
        ∑ i ∈ range (k + 1), (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2) =
      (1 / (2 * ((k : ℝ) + 1))) *
        (‖x - xSeq 0‖ ^ 2 / (τ 0 : ℝ) - ‖x - xSeq (k + 1)‖ ^ 2 / (τ (k + 1) : ℝ) +
          ‖y - ySeq 0‖ ^ 2 / (σ 0 : ℝ)) -
      (1 / ((k : ℝ) + 1)) *
        (1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖y - ySeq (k + 1)‖ ^ 2 +
      (1 / ((k : ℝ) + 1)) * ∑ i ∈ range k,
        (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
      (1 / ((k : ℝ) + 1)) * ∑ i ∈ range (k + 1),
        (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  linarith

/-- **Averaged upper bound `f(x̂_k, ŷ_k) - f(x*, y*)`**:
specialization of `Lemma 4.9` at `(x*, ŷ_k)`. -/
theorem fBilinear_apmmAvg_sub_saddle_le_of_norm_le
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hh_bot : ∀ w, h w ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hY_conv : Convex ℝ Y)
    (hg_dom : ∀ i, g (xSeq (i + 1)) ≠ ⊤)
    (hy_dom : ∀ i, ySeq (i + 1) ∈ Y ∧ h (ySeq (i + 1)) ≠ ⊤)
    {xStar : H₁} {yStar : H₂} (hsad : IsBilinearSaddlePoint K g h X Y xStar yStar)
    (k : ℕ) (hτ : 0 < τ k) :
    fBilinear K g h (apmmAvg xSeq k) (apmmAvg ySeq k) - fBilinear K g h xStar yStar +
      (1 / (2 * (τ (k + 1) : ℝ) * ((k : ℝ) + 1))) * ‖xStar - xSeq (k + 1)‖ ^ 2 +
      (1 / ((k : ℝ) + 1)) * (1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) *
        ‖apmmAvg ySeq k - ySeq (k + 1)‖ ^ 2 ≤
    (1 / (2 * (τ 0 : ℝ) * ((k : ℝ) + 1))) * ‖xStar - xSeq 0‖ ^ 2 +
      (1 / (2 * (σ 0 : ℝ) * ((k : ℝ) + 1))) * ‖apmmAvg ySeq k - ySeq 0‖ ^ 2 +
      (1 / ((k : ℝ) + 1)) * ∑ i ∈ range k,
        (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
      (1 / ((k : ℝ) + 1)) * ∑ i ∈ range (k + 1),
        (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 := by
  obtain ⟨hxS, _, hgS, _, _, _, hineq⟩ := isBilinearSaddlePoint_iff.mp hsad
  have hy_mem : apmmAvg ySeq k ∈ Y := apmmAvg_mem_convex_succ (fun i ↦ (hy_dom i).1) hY_conv k
  have hy_ne : h (apmmAvg ySeq k) ≠ ⊤ :=
    apmmAvg_mem_convex_succ (fun i ↦ (hy_dom i).2) (TauCeti.convex_setOf_ne_top hh_conv) k
  have hsp := (hineq xStar hxS hgS (apmmAvg ySeq k) hy_mem hy_ne).1
  have hbnd := lemma_f_sub_f_bounded_of_norm_le K g h X Y τ σ α β
    xSeq ySeq hstep_y hstep_x hbeta halpha hg_bot hg_conv hh_bot hh_conv
    hg_dom (fun i ↦ (hy_dom i).2) hxS hgS hy_mem hy_ne k hτ
  have hid := div_two_succ_eq k (‖xStar - xSeq 0‖ ^ 2) (‖xStar - xSeq (k + 1)‖ ^ 2)
    (‖apmmAvg ySeq k - ySeq 0‖ ^ 2) (τ 0 : ℝ) (τ (k + 1) : ℝ) (σ 0 : ℝ)
  linarith

/-- **Averaged lower bound `f(x*, y*) - f(x̂_k, ŷ_k)`**:
specialization of `Lemma 4.9` at `(x̂_k, y*)`. -/
theorem fBilinear_saddle_sub_apmmAvg_le_of_norm_le
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hh_bot : ∀ w, h w ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hX_conv : Convex ℝ X)
    (hx_dom : ∀ i, xSeq (i + 1) ∈ X ∧ g (xSeq (i + 1)) ≠ ⊤)
    (hh_dom : ∀ i, h (ySeq (i + 1)) ≠ ⊤)
    {xStar : H₁} {yStar : H₂} (hsad : IsBilinearSaddlePoint K g h X Y xStar yStar)
    (k : ℕ) (hτ : 0 < τ k) :
    fBilinear K g h xStar yStar - fBilinear K g h (apmmAvg xSeq k) (apmmAvg ySeq k) +
      (1 / (2 * (τ (k + 1) : ℝ) * ((k : ℝ) + 1))) * ‖apmmAvg xSeq k - xSeq (k + 1)‖ ^ 2 +
      (1 / ((k : ℝ) + 1)) * (1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) *
        ‖yStar - ySeq (k + 1)‖ ^ 2 ≤
    (1 / (2 * (τ 0 : ℝ) * ((k : ℝ) + 1))) * ‖apmmAvg xSeq k - xSeq 0‖ ^ 2 +
      (1 / (2 * (σ 0 : ℝ) * ((k : ℝ) + 1))) * ‖yStar - ySeq 0‖ ^ 2 +
      (1 / ((k : ℝ) + 1)) * ∑ i ∈ range k,
        (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
      (1 / ((k : ℝ) + 1)) * ∑ i ∈ range (k + 1),
        (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 := by
  obtain ⟨_, hyS, _, _, hhS, _, hineq⟩ := isBilinearSaddlePoint_iff.mp hsad
  have hx_mem : apmmAvg xSeq k ∈ X := apmmAvg_mem_convex_succ (fun i ↦ (hx_dom i).1) hX_conv k
  have hx_ne : g (apmmAvg xSeq k) ≠ ⊤ :=
    apmmAvg_mem_convex_succ (fun i ↦ (hx_dom i).2) (TauCeti.convex_setOf_ne_top hg_conv) k
  have hsp := (hineq (apmmAvg xSeq k) hx_mem hx_ne yStar hyS hhS).2
  have hbnd := lemma_f_sub_f_bounded_of_norm_le K g h X Y τ σ α β
    xSeq ySeq hstep_y hstep_x hbeta halpha hg_bot hg_conv hh_bot hh_conv
    (fun i ↦ (hx_dom i).2) hh_dom hx_mem hx_ne hyS hhS k hτ
  have hid := div_two_succ_eq k (‖apmmAvg xSeq k - xSeq 0‖ ^ 2)
    (‖apmmAvg xSeq k - xSeq (k + 1)‖ ^ 2) (‖yStar - ySeq 0‖ ^ 2)
    (τ 0 : ℝ) (τ (k + 1) : ℝ) (σ 0 : ℝ)
  linarith

end StepNormBounds

end Papers.arxiv_2305_17340
