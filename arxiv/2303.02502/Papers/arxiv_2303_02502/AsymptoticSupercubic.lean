module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502v1, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2303_02502.AsymptoticConeMoments

import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Supercubic Asymptotic Mean-Value Orders (`p ≥ 3`)

Pointwise fourth-order Taylor approximations and quadratic (`O(r^2)` local, `O(r^{2 + p(1-s)})`
nonlocal) asymptotic expansion rates for the classical and fractional `p`-Laplacians in the
supercubic regimes `p ≥ 4` (uniformly over `x`) and `p ∈ [3, 4)` (away from critical points via
the non-singular cone `gradQuadCone`) over any finite-dimensional real inner product space `E`.

## Main declarations

* `exists_abs_symmSecondDiffPLap_sub_hessian_le_of_four_le_uniform`,
  `exists_abs_symmSecondDiffPLap_sub_hessian_le_of_four_le`,
  `exists_abs_symmSecondDiffPLap_sub_hessian_le_of_four_le_center`,
  `exists_pv_integral_ball_sub_classicalPLaplacian_le_of_four_le`,
  `exists_asympExpPLap_sub_classicalPLaplacian_le_of_four_le`,
  `asympExp_pv_and_local_error_le_of_four_le`: uniform pointwise Taylor remainder and
  quadratic nonlocal/local asymptotic expansions for `4 ≤ p`.
* `exists_abs_symmSecondDiffPLap_sub_hessian_le_of_three_le_four_uniform`,
  `exists_abs_symmSecondDiffPLap_sub_hessian_le_of_three_le_four`,
  `exists_abs_symmSecondDiffPLap_sub_hessian_le_of_three_le_four_center`,
  `exists_symmSecondDiffPLap_sub_hessian_cone_le_of_three_lt_four_unif`,
  `exists_abs_symmSecondDiffPLap_sub_hessian_cone_le_of_three_lt_four`,
  `exists_abs_symmSecondDiffPLap_sub_hessian_cone_le_of_three_lt_four_center`,
  `exists_pv_integral_ball_sub_classicalPLaplacian_le_of_three_lt_four`,
  `exists_asympExpPLap_sub_classicalPLaplacian_le_of_three_lt_four`,
  `asympExp_pv_and_local_error_le_of_three_lt_four`,
  `asympExp_pv_and_local_error_le_of_three_lt_four_closure`: global `O(‖y‖^{p-2})`
  bound, non-singular cone `O(Φ(∇φ(x) · y / |y|) ‖y‖^2)` bound, and quadratic nonlocal/local
  asymptotic expansions for `3 ≤ p < 4` away from critical points.

## Source correspondence

* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  * Lemma 3.3 (lines 696–701) and Theorem 3.4 / Eq. (3.12) (lines 763–773):
    `exists_abs_symmSecondDiffPLap_sub_hessian_le_of_four_le`,
    `exists_abs_symmSecondDiffPLap_sub_hessian_le_of_four_le_center`,
    `exists_pv_integral_ball_sub_classicalPLaplacian_le_of_four_le`,
    `exists_asympExpPLap_sub_classicalPLaplacian_le_of_four_le`,
    `asympExp_pv_and_local_error_le_of_four_le`.
  * Lemma 3.5 (lines 790–795), Lemma 3.6 (lines 838–845), and Theorem 3.7 / Eq. (3.20)
    (lines 903–913):
    `exists_abs_symmSecondDiffPLap_sub_hessian_le_of_three_le_four`,
    `exists_abs_symmSecondDiffPLap_sub_hessian_cone_le_of_three_lt_four`,
    `exists_pv_integral_ball_sub_classicalPLaplacian_le_of_three_lt_four`,
    `exists_asympExpPLap_sub_classicalPLaplacian_le_of_three_lt_four`,
    `asympExp_pv_and_local_error_le_of_three_lt_four`,
    `asympExp_pv_and_local_error_le_of_three_lt_four_closure`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.Probability
open scoped Gradient InnerProductSpace Real Topology

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

/-! ### Shared Even-Order Supercubic Taylor Helpers -/

section SupercubicHelpers

private lemma rpow_mul_pow_of_nonneg {t q : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : k ≠ 0)
    (hqk : 0 < q + (k : ℝ)) : t ^ q * t ^ k = t ^ (q + (k : ℝ)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [zero_pow hk, mul_zero, Real.zero_rpow hqk.ne']
  · rw [← Real.rpow_natCast t k, ← Real.rpow_add ht_pos]

private lemma abs_rpow_sub_four_mul_abs_le {p a K : ℝ} (hp3 : 3 ≤ p) (hK : 0 ≤ K)
    (ha : |a| ≤ K) : |a| ^ (p - 4) * |a| ≤ K ^ (p - 3) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [abs_zero, mul_zero]; exact Real.rpow_nonneg hK _
  · rw [← Real.rpow_add_one (abs_pos.mpr ha0).ne', show p - 4 + 1 = p - 3 by ring]
    exact Real.rpow_le_rpow (abs_nonneg a) ha (by linarith)

private lemma fourthOrderTaylor_even_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {p M : ℝ} (hp3 : 3 ≤ p) (hM0 : 0 ≤ M)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hM : boundedContDiffNorm 4 (Metric.ball x₀ R) φ ≤ M)
    {x y : E} (hx : x ∈ Metric.ball x₀ (R / 2)) (hy : y ∈ Metric.ball (0 : E) (R / 2) \ {0}) :
    ∃ B c e₁ e₂ : ℝ,
      2 * B = ⟪hessianOperator φ x y, y⟫_ℝ ∧
      φ (x + y) - φ x = ⟪∇ φ x, y⟫_ℝ + (B + c + e₁) ∧
      φ (x - y) - φ x = -⟪∇ φ x, y⟫_ℝ + (B - c + e₂) ∧
      0 < ‖y‖ ∧ ‖y‖ ≤ 1 ∧ |⟪∇ φ x, y⟫_ℝ| ≤ M * ‖y‖ ∧
      |B + c + e₁| ≤ (1 / 2) * iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ * ‖y‖ ^ 2 ∧
      |B - c + e₂| ≤ (1 / 2) * iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ * ‖y‖ ^ 2 ∧
      |B + c + e₁| ≤ M * ‖y‖ ^ 2 ∧
      |B - c + e₂| ≤ M * ‖y‖ ^ 2 ∧
      (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * (|e₁| + |e₂|) ≤
        ((p - 1) / 12) * M ^ (p - 1) * ‖y‖ ^ (p + 2) ∧
      ((p - 1) * (p - 2) / 2) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 4) * |⟪∇ φ x, y⟫_ℝ| *
          |2 * B + e₁ + e₂| * |2 * c + e₁ - e₂| ≤
        ((p - 1) * (p - 2)) * M ^ (p - 1) * ‖y‖ ^ (p + 2) := by
  have hy_lt : ‖y‖ < R / 2 := by simpa [mem_ball_zero_iff] using hy.1
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy.2
  obtain ⟨hpos_eq, hneg_eq, _, hy1, ha, he_sum, h2B, h2c, hBce1, hBce2⟩ :=
    fourthOrderTaylor_bounds hR hφ hM hx hy_lt
  set a := ⟪∇ φ x, y⟫_ℝ
  set B := (1 / 2 : ℝ) * ⟪hessianOperator φ x y, y⟫_ℝ
  set c := cubicTerm φ x y
  set e₁ := φ (x + y) - φ x - a - B - c
  set e₂ := φ (x - y) - φ x - (-a) - B - (-c)
  have hp2 : 0 ≤ p - 2 := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have hMy_nn : 0 ≤ M * ‖y‖ := mul_nonneg hM0 hy_pos.le
  have hb1_K₀ : |B + c + e₁| ≤
      (1 / 2) * iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ * ‖y‖ ^ 2 := by
    have h1 := abs_sub_firstOrderTaylor_le (hφ.of_le (by norm_num)) hx hy_lt
    rwa [show φ (x + y) - φ x - a = B + c + e₁ by dsimp [e₁]; ring] at h1
  have hb2_K₀ : |B - c + e₂| ≤
      (1 / 2) * iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ * ‖y‖ ^ 2 := by
    have h2 := abs_sub_firstOrderTaylor_le (hφ.of_le (by norm_num)) hx (y := -y)
      (by simpa [norm_neg] using hy_lt)
    simp only [← sub_eq_add_neg, inner_neg_right, norm_neg] at h2
    rwa [show φ (x - y) - φ x - -a = B - c + e₂ by dsimp [e₂]; ring] at h2
  have ht1 : (p - 1) * |a| ^ (p - 2) * (|e₁| + |e₂|) ≤
      ((p - 1) / 12) * M ^ (p - 1) * ‖y‖ ^ (p + 2) := by
    have ha2 : |a| ^ (p - 2) ≤ (M * ‖y‖) ^ (p - 2) :=
      Real.rpow_le_rpow (abs_nonneg a) ha hp2
    calc (p - 1) * |a| ^ (p - 2) * (|e₁| + |e₂|)
        = (p - 1) * (|a| ^ (p - 2) * (|e₁| + |e₂|)) := by ring
      _ ≤ (p - 1) * ((M * ‖y‖) ^ (p - 2) * ((1 / 12) * M * ‖y‖ ^ 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul ha2 he_sum (by positivity) (Real.rpow_nonneg hMy_nn _)) hp1
      _ = ((p - 1) / 12) * (M ^ (p - 2) * M ^ 1) * (‖y‖ ^ (p - 2) * ‖y‖ ^ 4) := by
          rw [Real.mul_rpow hM0 hy_pos.le, pow_one]; ring
      _ = ((p - 1) / 12) * M ^ (p - 1) * ‖y‖ ^ (p + 2) := by
          rw [rpow_mul_pow_of_nonneg hM0 one_ne_zero (by push_cast; linarith),
            rpow_mul_pow_of_nonneg hy_pos.le (by norm_num) (by push_cast; linarith)]
          push_cast; ring_nf
  have ht2 : ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * |a| *
        |2 * B + e₁ + e₂| * |2 * c + e₁ - e₂| ≤
      ((p - 1) * (p - 2)) * M ^ (p - 1) * ‖y‖ ^ (p + 2) := by
    have ha3 : |a| ^ (p - 4) * |a| ≤ (M * ‖y‖) ^ (p - 3) :=
      abs_rpow_sub_four_mul_abs_le hp3 hMy_nn ha
    have hprod_Bc : |2 * B + e₁ + e₂| * |2 * c + e₁ - e₂| ≤
        (2 * M * ‖y‖ ^ 2) * (M * ‖y‖ ^ 3) :=
      mul_le_mul h2B h2c (abs_nonneg _) (by positivity)
    calc ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * |a| *
            |2 * B + e₁ + e₂| * |2 * c + e₁ - e₂|
        = ((p - 1) * (p - 2) / 2) * ((|a| ^ (p - 4) * |a|) *
            (|2 * B + e₁ + e₂| * |2 * c + e₁ - e₂|)) := by ring
      _ ≤ ((p - 1) * (p - 2) / 2) * ((M * ‖y‖) ^ (p - 3) *
            ((2 * M * ‖y‖ ^ 2) * (M * ‖y‖ ^ 3))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul ha3 hprod_Bc (by positivity) (Real.rpow_nonneg hMy_nn _))
            (by positivity)
      _ = ((p - 1) * (p - 2)) * (M ^ (p - 3) * M ^ 2) * (‖y‖ ^ (p - 3) * ‖y‖ ^ 5) := by
          rw [Real.mul_rpow hM0 hy_pos.le]; ring
      _ = ((p - 1) * (p - 2)) * M ^ (p - 1) * ‖y‖ ^ (p + 2) := by
          rw [rpow_mul_pow_of_nonneg hM0 (by norm_num) (by push_cast; linarith),
            rpow_mul_pow_of_nonneg hy_pos.le (by norm_num) (by push_cast; linarith)]
          push_cast; ring_nf
  exact ⟨B, c, e₁, e₂, by dsimp [B]; ring, hpos_eq, hneg_eq, hy_pos, hy1, ha,
    hb1_K₀, hb2_K₀, hBce1, hBce2, ht1, ht2⟩

end SupercubicHelpers

/-! ### Section 1: Superquartic Regime `p ≥ 4` -/

section Superquartic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Uniform-in-`(p, M)` pointwise quadratic Taylor approximation of `symmSecondDiffPLap p φ x y`
for `4 ≤ p` and `boundedContDiffNorm 4 (ball x₀ R) φ ≤ M`. -/
theorem exists_abs_symmSecondDiffPLap_sub_hessian_le_of_four_le_uniform
    {p M : ℝ} (hp : 4 ≤ p) (hM0 : 0 ≤ M) :
    ∃ C > 0, ∀ {x₀ : E} {R : ℝ}, R < 1 →
      ∀ {φ : E → ℝ}, IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ →
        boundedContDiffNorm 4 (Metric.ball x₀ R) φ ≤ M →
        ∀ {x y : E}, x ∈ Metric.ball x₀ (R / 2) → y ∈ Metric.ball (0 : E) (R / 2) \ {0} →
          |symmSecondDiffPLap p φ x y -
              (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
                ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤ C * ‖y‖ ^ 2 := by
  have hp3 : 0 ≤ p - 3 := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  let C : ℝ := ((p - 1) / 12 + (p - 1) * (p - 2) +
    ((p - 1) * (p - 2) * (p - 3) / 3) * (2 : ℝ) ^ (p - 4)) * M ^ (p - 1) + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun {x₀ R} hR {φ} hφ hM {x y} hx hy ↦ ?_⟩
  obtain ⟨B, c, e₁, e₂, h2B_eq, hpos_eq, hneg_eq, hy_pos, hy1, ha, _, _, hBce1, hBce2, ht1, ht2⟩ :=
    fourthOrderTaylor_even_bounds (by linarith : 3 ≤ p) hM0 hR hφ hM hx hy
  set a := ⟪∇ φ x, y⟫_ℝ
  have hsym := abs_pLaplaceVec_symmPair_le_of_four_le hp a B c e₁ e₂
  rw [← hpos_eq, ← hneg_eq] at hsym
  nth_rw 1 [h2B_eq] at hsym
  have hy21 : ‖y‖ ^ 2 ≤ ‖y‖ :=
    (pow_le_pow_of_le_one (norm_nonneg y) hy1 (by norm_num : 1 ≤ 2)).trans_eq (pow_one ‖y‖)
  have hMy_nonneg : 0 ≤ M * ‖y‖ := mul_nonneg hM0 hy_pos.le
  have ht3_part : ∀ q : ℝ, |q| ≤ M * ‖y‖ ^ 2 →
      (|a| + |q|) ^ (p - 4) * |q| ^ 3 ≤
        (2 : ℝ) ^ (p - 4) * M ^ (p - 1) * ‖y‖ ^ (p + 2) := fun q hq ↦ by
    have haq : |a| + |q| ≤ 2 * M * ‖y‖ := by
      calc |a| + |q| ≤ M * ‖y‖ + M * ‖y‖ ^ 2 := add_le_add ha hq
        _ ≤ M * ‖y‖ + M * ‖y‖ := add_le_add_right (mul_le_mul_of_nonneg_left hy21 hM0) _
        _ = 2 * M * ‖y‖ := by ring
    have h2My_nn : 0 ≤ 2 * M * ‖y‖ := mul_nonneg (mul_nonneg zero_le_two hM0) hy_pos.le
    calc (|a| + |q|) ^ (p - 4) * |q| ^ 3
        ≤ (2 * M * ‖y‖) ^ (p - 4) * (M * ‖y‖ ^ 2) ^ 3 :=
          mul_le_mul (Real.rpow_le_rpow (add_nonneg (abs_nonneg a) (abs_nonneg q)) haq
              (by linarith))
            (pow_le_pow_left₀ (abs_nonneg q) hq 3) (pow_nonneg (abs_nonneg q) 3)
            (Real.rpow_nonneg h2My_nn _)
      _ = (2 : ℝ) ^ (p - 4) * (M ^ (p - 4) * M ^ 3) * (‖y‖ ^ (p - 4) * ‖y‖ ^ 6) := by
          rw [mul_assoc 2 M ‖y‖, Real.mul_rpow zero_le_two hMy_nonneg,
            Real.mul_rpow hM0 hy_pos.le]; ring
      _ = (2 : ℝ) ^ (p - 4) * M ^ (p - 1) * ‖y‖ ^ (p + 2) := by
          rw [rpow_mul_pow_of_nonneg hM0 (by norm_num) (by push_cast; linarith),
            rpow_mul_pow_of_nonneg hy_pos.le (by norm_num) (by push_cast; linarith)]
          push_cast; ring_nf
  have ht3 : ((p - 1) * (p - 2) * (p - 3) / 6) *
        ((|a| + |B + c + e₁|) ^ (p - 4) * |B + c + e₁| ^ 3 +
         (|a| + |B - c + e₂|) ^ (p - 4) * |B - c + e₂| ^ 3) ≤
      ((p - 1) * (p - 2) * (p - 3) / 3) * (2 : ℝ) ^ (p - 4) * M ^ (p - 1) * ‖y‖ ^ (p + 2) := by
    have hcoeff : 0 ≤ (p - 1) * (p - 2) * (p - 3) / 6 := by positivity
    exact (mul_le_mul_of_nonneg_left (add_le_add (ht3_part _ hBce1) (ht3_part _ hBce2))
      hcoeff).trans_eq (by ring)
  have hnum : |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x) -
        (p - 1) * |a| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ| ≤
      C * ‖y‖ ^ (p + 2) := by
    have hsum := hsym.trans (add_le_add (add_le_add ht1 ht2) ht3)
    refine hsum.trans ?_
    have hC_ge : ((p - 1) / 12 + (p - 1) * (p - 2) +
        ((p - 1) * (p - 2) * (p - 3) / 3) * (2 : ℝ) ^ (p - 4)) * M ^ (p - 1) ≤ C := by
      dsimp only [C]; linarith
    exact (le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hy_pos.le _))
  rw [symmSecondDiffPLap_def, ← sub_div, abs_div, abs_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
  calc |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x) -
          (p - 1) * |a| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ| / ‖y‖ ^ p
      ≤ (C * ‖y‖ ^ (p + 2)) / ‖y‖ ^ p :=
        div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hy_pos.le _)
    _ = C * ‖y‖ ^ 2 := by
        rw [mul_div_assoc, ← Real.rpow_sub hy_pos, show p + 2 - p = (2 : ℝ) by ring, Real.rpow_two]

/-- Pointwise quadratic Taylor approximation of `symmSecondDiffPLap p φ x y` for `4 ≤ p` and
`φ ∈ C_b^4(ball x₀ R)` (`R < 1`), uniform over `x ∈ ball x₀ (R / 2)` and
`y ∈ ball 0 (R / 2) \ {0}`. -/
theorem exists_abs_symmSecondDiffPLap_sub_hessian_le_of_four_le
    {p : ℝ} (hp : 4 ≤ p) {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {x y : E}, x ∈ Metric.ball x₀ (R / 2) → y ∈ Metric.ball (0 : E) (R / 2) \ {0} →
      |symmSecondDiffPLap p φ x y -
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
            ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤ C * ‖y‖ ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_symmSecondDiffPLap_sub_hessian_le_of_four_le_uniform
    (E := E) hp (boundedContDiffNorm_nonneg 4 (Metric.ball x₀ R) φ)
  exact ⟨C, hC_pos, fun hx hy ↦ hC hR hφ le_rfl hx hy⟩

/-- Center specialization (`x = x₀`) of `exists_abs_symmSecondDiffPLap_sub_hessian_le_of_four_le`.
-/
theorem exists_abs_symmSecondDiffPLap_sub_hessian_le_of_four_le_center
    {p : ℝ} (hp : 4 ≤ p) {x : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x R) φ) :
    ∃ C > 0, ∀ y ∈ Metric.ball (0 : E) (R / 2) \ {0},
      |symmSecondDiffPLap p φ x y -
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
            ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤ C * ‖y‖ ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_symmSecondDiffPLap_sub_hessian_le_of_four_le hp hR hφ
  refine ⟨C, hC_pos, fun y hy ↦ ?_⟩
  have hR2_pos : 0 < R / 2 :=
    (norm_nonneg y).trans_lt (by simpa [mem_ball_zero_iff] using hy.1)
  exact hC (Metric.mem_ball_self hR2_pos) hy

end Superquartic

section SuperquarticAsymptotic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Uniform nonlocal principal-value expansion for `4 ≤ p`: for `1 ≤ dim E`, `s < 1`, `R < 1`,
and `φ ∈ C_b^4(ball x₀ R)`, there exists `C > 0` depending only on `(s, p, E, ‖φ‖_{C_b^4})` such
that for every `0 < r < R / 2` and `x ∈ ball x₀ (R / 2)`, the truncated fractional integral on
`ball 0 r \ ball 0 ε` converges as `ε → 0⁺` to `(1 / 2)` times the symmetrized ball integral, and
approximates `(2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x * r ^ (p * (1 - s))`
within `C * r ^ (2 + p * (1 - s))`. -/
theorem exists_pv_integral_ball_sub_classicalPLaplacian_le_of_four_le
    (hd : 1 ≤ Module.finrank ℝ E) {s p : ℝ} (hs₁ : s < 1) (hp : 4 ≤ p)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      IntegrableOn (fun y : E ↦
          symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
        (Metric.ball (0 : E) r) volume ∧
        Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
            pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
          (𝓝[>] 0)
          (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
            symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
        |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
              symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
            (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x *
              r ^ (p * (1 - s))| ≤
          C * r ^ (2 + p * (1 - s)) := by
  obtain ⟨B, hB_pos, hB⟩ := exists_abs_symmSecondDiffPLap_sub_hessian_le_of_four_le hp hR hφ
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hp1 : 1 < p := by linarith
  have hγ : -((1 - s) * p) < 2 := by nlinarith
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hd
  have hv1_pos : 0 < (volume : Measure E).real (Metric.ball (0 : E) 1) := by
    rw [volume_real_ball_eq_toSphere_mul_rpow hd one_pos]
    exact mul_pos (div_pos (by positivity) hd_pos) (toSphere_real_univ_pos hd)
  let K : ℝ := (((Module.finrank ℝ E : ℝ) * (volume : Measure E).real (Metric.ball (0 : E) 1)) /
      (2 * (2 + p * (1 - s)))) * B
  refine ⟨K, by positivity, fun {r} hr0 hrR {x} hx ↦ ?_⟩
  refine integrableOn_and_pv_sub_classicalPLaplacian_le_of_pointwise hd hs₁ hp1 hγ
    (hφ.of_le (by norm_num)) hx hr0 hrR (fun hp2 ↦ absurd hp2 (by linarith)) fun y hy ↦ ?_
  exact (hB hx ⟨Metric.ball_subset_ball hrR.le hy.1, hy.2⟩).trans_eq (by rw [Real.rpow_two])

/-- Uniform local sphere and ball expansions for `4 ≤ p` (with constant independent of `s`):
both `asympExpPLapSphere` and `asympExpPLapBall` approximate `classicalPLaplacian p φ x` to order
`O(r ^ 2)` uniformly in `x ∈ ball x₀ (R / 2)` and `0 < r < R / 2`. -/
theorem exists_asympExpPLap_sub_classicalPLaplacian_le_of_four_le
    (hd : 1 ≤ Module.finrank ℝ E) {p : ℝ} (hp : 4 ≤ p)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ 2 ∧
        |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ 2 := by
  obtain ⟨B, hB_pos, hB⟩ := exists_abs_symmSecondDiffPLap_sub_hessian_le_of_four_le hp hR hφ
  have hp1 : 1 < p := by linarith
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hd
  have ha_pos : 0 < asympExpPLapConst p E := asympExpPLapConst_pos hd (by linarith)
  let C₁ : ℝ := asympExpPLapConst p E * B
  let C₂ : ℝ := (((p + (Module.finrank ℝ E : ℝ)) * asympExpPLapConst p E) /
      ((Module.finrank ℝ E : ℝ) + p + 2)) * B
  refine ⟨max C₁ C₂, lt_max_of_lt_left (by positivity), fun {r} hr0 hrR {x} hx ↦ ?_⟩
  obtain ⟨hsph, hball⟩ := asympExpPLap_sub_classicalPLaplacian_le_of_pointwise (γ := 2)
    hd hp1 (by linarith) (hφ.of_le (by norm_num)) hx hr0 hrR
    (fun hp2 ↦ absurd hp2 (by linarith)) fun y hy ↦ by
      have hy_lt : ‖y‖ < R / 2 := (mem_closedBall_zero_iff.mp hy.1).trans_lt hrR
      exact (hB hx ⟨by simpa [mem_ball_zero_iff] using hy_lt, hy.2⟩).trans_eq
        (by rw [Real.rpow_two])
  rw [Real.rpow_two] at hsph hball
  exact ⟨hsph.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r)),
    hball.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg r))⟩

/-- Combined nonlocal principal-value `(Id1)` and local mean-value `(Id2)` quadratic expansion
rates for `4 ≤ p`. -/
theorem asympExp_pv_and_local_error_le_of_four_le
    (hd : 1 ≤ Module.finrank ℝ E) {s p : ℝ} (hs₁ : s < 1) (hp : 4 ≤ p)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
          pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
        (𝓝[>] 0)
        (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
          symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
        |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
              symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
            (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x *
              r ^ (p * (1 - s))| ≤ C * r ^ (2 + p * (1 - s)) ∧
        |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ 2 ∧
        |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_pv_integral_ball_sub_classicalPLaplacian_le_of_four_le hd hs₁ hp hR hφ
  obtain ⟨C₂, _, hC₂⟩ :=
    exists_asympExpPLap_sub_classicalPLaplacian_le_of_four_le hd hp hR hφ
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁_pos, fun {r} hr0 hrR {x} hx ↦ ?_⟩
  obtain ⟨_, hpv_tendsto, hpv_err⟩ := hC₁ hr0 hrR hx
  obtain ⟨hsph, hball⟩ := hC₂ hr0 hrR hx
  exact ⟨hpv_tendsto,
    hpv_err.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0.le _)),
    hsph.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg r)),
    hball.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg r))⟩

end SuperquarticAsymptotic

/-! ### Section 2: Cubic-to-Quartic Regime `p ∈ [3, 4)` -/

section CubicToQuarticPointwise

private lemma abs_pLaplaceVec_cone_secondTaylor_p_sub_three_le {p : ℝ} (hp3 : 3 ≤ p) :
    ∃ C > 0, ∀ a b : ℝ, a ≠ 0 → |b| ≤ |a| / 2 →
      |pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b -
          ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a * b ^ 2| ≤
        C * |p - 3| * |a| ^ (p - 4) * |b| ^ 3 := by
  rcases eq_or_lt_of_le hp3 with rfl | hp3_gt
  · refine ⟨1, one_pos, fun a b ha hba ↦ ?_⟩
    have hzero : pLaplaceVec 3 (a + b) - pLaplaceVec 3 a - (3 - 1) * |a| ^ (3 - 2 : ℝ) * b -
        ((3 - 1) * (3 - 2) / 2) * |a| ^ (3 - 4 : ℝ) * a * b ^ 2 = 0 := by
      have hexp1 : (3 - 2 : ℝ) = 1 := by norm_num
      have hexp2 : (3 - 4 : ℝ) = -1 := by norm_num
      have hexp3 : (3 - 1 : ℝ) = 2 := by norm_num
      rw [pLaplaceVec_real_eq, pLaplaceVec_real_eq, hexp1, hexp2, hexp3, Real.rpow_one,
        Real.rpow_one, Real.rpow_neg_one]
      rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
      · have hab_neg : a + b < 0 := by
          have := (abs_le.mp hba).2; rw [abs_of_neg ha_neg] at this; linarith
        rw [abs_of_neg ha_neg, abs_of_neg hab_neg]
        field_simp [ha_neg.ne]; ring
      · exact absurd rfl ha
      · have hab_pos : 0 < a + b := by
          have := (abs_le.mp hba).1; rw [abs_of_pos ha_pos] at this; linarith
        rw [abs_of_pos ha_pos, abs_of_pos hab_pos]
        field_simp [ha_pos.ne']; ring
    rw [hzero, abs_zero, sub_self, abs_zero]; simp
  · obtain ⟨C₀, hC₀_pos, hC₀⟩ := abs_pLaplaceVec_cone_secondTaylor_le (by linarith : 1 < p)
    have hp3_pos : 0 < p - 3 := sub_pos.mpr hp3_gt
    refine ⟨C₀ / (p - 3), div_pos hC₀_pos hp3_pos, fun a b ha hba ↦ ?_⟩
    rw [abs_of_pos hp3_pos, div_mul_cancel₀ _ hp3_pos.ne']
    exact hC₀ a b ha hba

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Uniform-in-`(p, M)` global `O(‖y‖^{p-2})` Taylor bound on `symmSecondDiffPLap p φ x y` for
`3 ≤ p ≤ 4` and `boundedContDiffNorm 4 (ball x₀ R) φ ≤ M`. -/
theorem exists_abs_symmSecondDiffPLap_sub_hessian_le_of_three_le_four_uniform
    {p M : ℝ} (hp3 : 3 ≤ p) (hp4 : p ≤ 4) (hM0 : 0 ≤ M) :
    ∃ C > 0, ∀ {x₀ : E} {R : ℝ}, R < 1 →
      ∀ {φ : E → ℝ}, IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ →
        boundedContDiffNorm 4 (Metric.ball x₀ R) φ ≤ M →
        ∀ {x y : E}, x ∈ Metric.ball x₀ (R / 2) → y ∈ Metric.ball (0 : E) (R / 2) \ {0} →
          |symmSecondDiffPLap p φ x y -
              (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
                ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤ C * ‖y‖ ^ (p - 2) := by
  obtain ⟨C₀, hC₀_pos, hsym₀⟩ := abs_pLaplaceVec_symmPair_le_of_three_le_four hp3 hp4
  have hp2 : 0 ≤ p - 2 := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  let C : ℝ := ((p - 1) / 12 + (p - 1) * (p - 2) + 2 * C₀) * M ^ (p - 1) + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun {x₀ R} hR {φ} hφ hM {x y} hx hy ↦ ?_⟩
  obtain ⟨B, c, e₁, e₂, h2B_eq, hpos_eq, hneg_eq, hy_pos, hy1, _, _, _, hBce1, hBce2, ht1₀, ht2₀⟩ :=
    fourthOrderTaylor_even_bounds hp3 hM0 hR hφ hM hx hy
  set a := ⟪∇ φ x, y⟫_ℝ
  have hsym := hsym₀ a B c e₁ e₂
  rw [← hpos_eq, ← hneg_eq] at hsym
  nth_rw 1 [h2B_eq] at hsym
  have hy_exp : ‖y‖ ^ (p + 2) ≤ ‖y‖ ^ (2 * p - 2) :=
    Real.rpow_le_rpow_of_exponent_ge hy_pos hy1 (by linarith)
  have ht1 : (p - 1) * |a| ^ (p - 2) * (|e₁| + |e₂|) ≤
      ((p - 1) / 12) * M ^ (p - 1) * ‖y‖ ^ (2 * p - 2) :=
    ht1₀.trans (mul_le_mul_of_nonneg_left hy_exp (by positivity))
  have ht2 : ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * |a| *
        |2 * B + e₁ + e₂| * |2 * c + e₁ - e₂| ≤
      ((p - 1) * (p - 2)) * M ^ (p - 1) * ‖y‖ ^ (2 * p - 2) :=
    ht2₀.trans (mul_le_mul_of_nonneg_left hy_exp (by positivity))
  have ht3_part : ∀ q : ℝ, |q| ≤ M * ‖y‖ ^ 2 →
      |q| ^ (p - 1) ≤ M ^ (p - 1) * ‖y‖ ^ (2 * p - 2) := fun q hq ↦ by
    calc |q| ^ (p - 1) ≤ (M * ‖y‖ ^ 2) ^ (p - 1) :=
          Real.rpow_le_rpow (abs_nonneg q) hq hp1
      _ = M ^ (p - 1) * (‖y‖ ^ (2 : ℝ)) ^ (p - 1) := by
          rw [Real.mul_rpow hM0 (sq_nonneg ‖y‖), Real.rpow_two]
      _ = M ^ (p - 1) * ‖y‖ ^ (2 * p - 2) := by
          rw [← Real.rpow_mul hy_pos.le]; congr 2; ring
  have ht3 : C₀ * (|B + c + e₁| ^ (p - 1) + |B - c + e₂| ^ (p - 1)) ≤
      2 * C₀ * M ^ (p - 1) * ‖y‖ ^ (2 * p - 2) :=
    (mul_le_mul_of_nonneg_left (add_le_add (ht3_part _ hBce1) (ht3_part _ hBce2))
      hC₀_pos.le).trans_eq (by ring)
  have hnum : |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x) -
        (p - 1) * |a| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ| ≤
      C * ‖y‖ ^ (2 * p - 2) := by
    have hsum := hsym.trans (add_le_add (add_le_add ht1 ht2) ht3)
    have hC_ge : ((p - 1) / 12 + (p - 1) * (p - 2) + 2 * C₀) * M ^ (p - 1) ≤ C := by
      dsimp only [C]; linarith
    exact hsum.trans ((le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hy_pos.le _)))
  rw [symmSecondDiffPLap_def, ← sub_div, abs_div, abs_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
  calc |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x) -
          (p - 1) * |a| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ| / ‖y‖ ^ p
      ≤ (C * ‖y‖ ^ (2 * p - 2)) / ‖y‖ ^ p :=
        div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hy_pos.le _)
    _ = C * ‖y‖ ^ (p - 2) := by
        rw [mul_div_assoc, ← Real.rpow_sub hy_pos, show 2 * p - 2 - p = p - 2 by ring]

/-- Global `O(‖y‖^{p-2})` Taylor bound on `symmSecondDiffPLap p φ x y` for `3 ≤ p ≤ 4` and
`φ ∈ C_b^4(ball x₀ R)` (`R < 1`). -/
theorem exists_abs_symmSecondDiffPLap_sub_hessian_le_of_three_le_four
    {p : ℝ} (hp3 : 3 ≤ p) (hp4 : p ≤ 4) {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {x y : E}, x ∈ Metric.ball x₀ (R / 2) → y ∈ Metric.ball (0 : E) (R / 2) \ {0} →
      |symmSecondDiffPLap p φ x y -
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
            ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤ C * ‖y‖ ^ (p - 2) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_symmSecondDiffPLap_sub_hessian_le_of_three_le_four_uniform
    (E := E) hp3 hp4 (boundedContDiffNorm_nonneg 4 (Metric.ball x₀ R) φ)
  exact ⟨C, hC_pos, fun hx hy ↦ hC hR hφ le_rfl hx hy⟩

/-- Center specialization (`x = x₀`) of
`exists_abs_symmSecondDiffPLap_sub_hessian_le_of_three_le_four`. -/
theorem exists_abs_symmSecondDiffPLap_sub_hessian_le_of_three_le_four_center
    {p : ℝ} (hp3 : 3 ≤ p) (hp4 : p ≤ 4) {x : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x R) φ) :
    ∃ C > 0, ∀ y ∈ Metric.ball (0 : E) (R / 2) \ {0},
      |symmSecondDiffPLap p φ x y -
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
            ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤ C * ‖y‖ ^ (p - 2) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_abs_symmSecondDiffPLap_sub_hessian_le_of_three_le_four hp3 hp4 hR hφ
  refine ⟨C, hC_pos, fun y hy ↦ ?_⟩
  have hR2_pos : 0 < R / 2 :=
    (norm_nonneg y).trans_lt (by simpa [mem_ball_zero_iff] using hy.1)
  exact hC (Metric.mem_ball_self hR2_pos) hy

/-- Uniform-in-`(p, M)` quadratic Taylor bound inside the non-singular cone
`gradQuadCone (iteratedFDerivSupNorm 2 (ball x₀ R) φ) (∇ φ x)` for `3 ≤ p`. -/
theorem exists_symmSecondDiffPLap_sub_hessian_cone_le_of_three_lt_four_unif
    {p M : ℝ} (hp3 : 3 ≤ p) (hM0 : 0 ≤ M) :
    ∃ C > 0, ∀ {x₀ : E} {R : ℝ}, R < 1 →
      ∀ {φ : E → ℝ}, IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ →
        boundedContDiffNorm 4 (Metric.ball x₀ R) φ ≤ M →
        ∀ {x y : E}, x ∈ Metric.ball x₀ (R / 2) →
          y ∈ (Metric.ball (0 : E) (R / 2) \ {0}) ∩
              gradQuadCone (iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ) (∇ φ x) →
          |symmSecondDiffPLap p φ x y -
              (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
                ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤
            C * (1 + (p - 3) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 4)) * ‖y‖ ^ 2 := by
  obtain ⟨C₃, hC₃_pos, hcone_tay⟩ := abs_pLaplaceVec_cone_secondTaylor_p_sub_three_le hp3
  have hp3_nn : 0 ≤ p - 3 := by linarith
  have hp2_nn : 0 ≤ p - 2 := by linarith
  have hp1_nn : 0 ≤ p - 1 := by linarith
  let C : ℝ := max (((p - 1) / 12 + (p - 1) * (p - 2)) * M ^ (p - 1)) (2 * C₃ * M ^ 3) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max (((p - 1) / 12 + (p - 1) * (p - 2)) * M ^ (p - 1)) (2 * C₃ * M ^ 3) :=
      le_max_of_le_left (by positivity)
    dsimp [C]; linarith
  refine ⟨C, hC_pos, fun {x₀ R} hR {φ} hφ hM {x y} hx ⟨hy, hy_cone⟩ ↦ ?_⟩
  obtain ⟨B, c, e₁, e₂, h2B_eq, hpos_eq, hneg_eq, hy_pos, _, _, hb1_K₀, hb2_K₀,
    hBce1, hBce2, ht1₀, ht2₀⟩ := fourthOrderTaylor_even_bounds hp3 hM0 hR hφ hM hx hy
  set a := ⟪∇ φ x, y⟫_ℝ
  set K₀ := iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ
  have hK₀_nn : 0 ≤ K₀ := iteratedFDerivSupNorm_nonneg 2 _ _
  have ha_ne : a ≠ 0 := inner_ne_zero_of_mem_gradQuadCone hK₀_nn hy_cone
  have hcone_lt : K₀ * ‖y‖ ^ 2 < |a| := mem_gradQuadCone_iff.mp hy_cone
  have hb1_cone : |B + c + e₁| ≤ |a| / 2 := by linarith
  have hb2_cone : |B - c + e₂| ≤ |-a| / 2 := by rw [abs_neg]; linarith
  have hrem_pos := hcone_tay a (B + c + e₁) ha_ne hb1_cone
  have hrem_neg := hcone_tay (-a) (B - c + e₂) (neg_ne_zero.mpr ha_ne) hb2_cone
  rw [pLaplaceVec_neg, abs_neg, ← hneg_eq] at hrem_neg
  rw [← hpos_eq] at hrem_pos
  set R₁ := pLaplaceVec p (φ (x + y) - φ x) - pLaplaceVec p a -
    (p - 1) * |a| ^ (p - 2) * (B + c + e₁) -
    ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a * (B + c + e₁) ^ 2
  set R₂ := pLaplaceVec p (φ (x - y) - φ x) - -pLaplaceVec p a -
    (p - 1) * |a| ^ (p - 2) * (B - c + e₂) -
    ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * (-a) * (B - c + e₂) ^ 2
  have hident : pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x) -
      (p - 1) * |a| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ =
      (p - 1) * |a| ^ (p - 2) * (e₁ + e₂) +
        ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a *
          ((2 * B + e₁ + e₂) * (2 * c + e₁ - e₂)) +
        (R₁ + R₂) := by
    rw [← h2B_eq]; dsimp only [R₁, R₂]; ring
  have ht1 : |(p - 1) * |a| ^ (p - 2) * (e₁ + e₂)| ≤
      ((p - 1) / 12) * M ^ (p - 1) * ‖y‖ ^ (p + 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hp1_nn,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]
    exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ht1₀
  have ht2 : |((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a *
        ((2 * B + e₁ + e₂) * (2 * c + e₁ - e₂))| ≤
      ((p - 1) * (p - 2)) * M ^ (p - 1) * ‖y‖ ^ (p + 2) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _), ← mul_assoc]
    exact ht2₀
  have ha_dir : |a| ^ (p - 4) = |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 4) * ‖y‖ ^ (p - 4) := by
    have hy_decomp : y = ‖y‖ • (‖y‖⁻¹ • y) := by
      rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
    conv_lhs => rw [show a = ⟪∇ φ x, y⟫_ℝ from rfl, hy_decomp, real_inner_smul_right,
      abs_mul, abs_of_nonneg hy_pos.le]
    rw [Real.mul_rpow hy_pos.le (abs_nonneg _), mul_comm]
  have ht3 : |R₁ + R₂| ≤
      (2 * C₃ * M ^ 3) * ((p - 3) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 4)) * ‖y‖ ^ (p + 2) := by
    have hb_cube : |B + c + e₁| ^ 3 + |B - c + e₂| ^ 3 ≤ 2 * M ^ 3 * ‖y‖ ^ 6 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hBce1 3
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hBce2 3
      linarith [show (M * ‖y‖ ^ 2) ^ 3 = M ^ 3 * ‖y‖ ^ 6 by ring]
    calc |R₁ + R₂| ≤ |R₁| + |R₂| := abs_add_le _ _
      _ ≤ C₃ * |p - 3| * |a| ^ (p - 4) * |B + c + e₁| ^ 3 +
            C₃ * |p - 3| * |a| ^ (p - 4) * |B - c + e₂| ^ 3 := add_le_add hrem_pos hrem_neg
      _ = (C₃ * (p - 3) * |a| ^ (p - 4)) * (|B + c + e₁| ^ 3 + |B - c + e₂| ^ 3) := by
            rw [abs_of_nonneg hp3_nn]; ring
      _ ≤ (C₃ * (p - 3) * |a| ^ (p - 4)) * (2 * M ^ 3 * ‖y‖ ^ 6) :=
            mul_le_mul_of_nonneg_left hb_cube (by positivity)
      _ = (2 * C₃ * M ^ 3) * ((p - 3) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 4)) *
            (‖y‖ ^ (p - 4) * ‖y‖ ^ 6) := by rw [ha_dir]; ring
      _ = (2 * C₃ * M ^ 3) * ((p - 3) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 4)) * ‖y‖ ^ (p + 2) := by
            rw [rpow_mul_pow_of_nonneg hy_pos.le (by norm_num) (by push_cast; linarith)]
            push_cast; ring_nf
  have hC1 : ((p - 1) / 12 + (p - 1) * (p - 2)) * M ^ (p - 1) ≤ C := by
    dsimp [C]; linarith [le_max_left (((p - 1) / 12 + (p - 1) * (p - 2)) * M ^ (p - 1))
      (2 * C₃ * M ^ 3)]
  have hC2 : 2 * C₃ * M ^ 3 ≤ C := by
    dsimp [C]; linarith [le_max_right (((p - 1) / 12 + (p - 1) * (p - 2)) * M ^ (p - 1))
      (2 * C₃ * M ^ 3)]
  have hnum : |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x) -
        (p - 1) * |a| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ| ≤
      C * (1 + (p - 3) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 4)) * ‖y‖ ^ (p + 2) := by
    rw [hident]
    calc |(p - 1) * |a| ^ (p - 2) * (e₁ + e₂) +
            ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a *
              ((2 * B + e₁ + e₂) * (2 * c + e₁ - e₂)) + (R₁ + R₂)|
        ≤ (|(p - 1) * |a| ^ (p - 2) * (e₁ + e₂)| +
            |((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a *
              ((2 * B + e₁ + e₂) * (2 * c + e₁ - e₂))|) + |R₁ + R₂| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ (((p - 1) / 12 + (p - 1) * (p - 2)) * M ^ (p - 1)) * ‖y‖ ^ (p + 2) +
            (2 * C₃ * M ^ 3) * ((p - 3) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 4)) *
              ‖y‖ ^ (p + 2) := by linarith
      _ ≤ C * ‖y‖ ^ (p + 2) +
            C * ((p - 3) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 4)) * ‖y‖ ^ (p + 2) :=
          add_le_add (mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hy_pos.le _))
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC2 (by positivity))
              (Real.rpow_nonneg hy_pos.le _))
      _ = C * (1 + (p - 3) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 4)) * ‖y‖ ^ (p + 2) := by ring
  rw [symmSecondDiffPLap_def, ← sub_div, abs_div, abs_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
  calc |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x) -
          (p - 1) * |a| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ| / ‖y‖ ^ p
      ≤ (C * (1 + (p - 3) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 4)) * ‖y‖ ^ (p + 2)) / ‖y‖ ^ p :=
        div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hy_pos.le _)
    _ = C * (1 + (p - 3) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 4)) * ‖y‖ ^ 2 := by
        rw [mul_div_assoc, ← Real.rpow_sub hy_pos, show p + 2 - p = (2 : ℝ) by ring, Real.rpow_two]

/-- Quadratic Taylor bound inside the non-singular cone
`gradQuadCone (iteratedFDerivSupNorm 2 (ball x₀ R) φ) (∇ φ x)` for `3 ≤ p` and
`φ ∈ C_b^4(ball x₀ R)` (`R < 1`). -/
theorem exists_abs_symmSecondDiffPLap_sub_hessian_cone_le_of_three_lt_four
    {p : ℝ} (hp3 : 3 ≤ p) {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {x y : E}, x ∈ Metric.ball x₀ (R / 2) →
      y ∈ (Metric.ball (0 : E) (R / 2) \ {0}) ∩
          gradQuadCone (iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ) (∇ φ x) →
      |symmSecondDiffPLap p φ x y -
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
            ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤
        C * (1 + (p - 3) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 4)) * ‖y‖ ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := exists_symmSecondDiffPLap_sub_hessian_cone_le_of_three_lt_four_unif
    (E := E) hp3 (boundedContDiffNorm_nonneg 4 (Metric.ball x₀ R) φ)
  exact ⟨C, hC_pos, fun hx hy ↦ hC hR hφ le_rfl hx hy⟩

/-- Center specialization (`x = x₀`) of
`exists_abs_symmSecondDiffPLap_sub_hessian_cone_le_of_three_lt_four`. -/
theorem exists_abs_symmSecondDiffPLap_sub_hessian_cone_le_of_three_lt_four_center
    {p : ℝ} (hp3 : 3 ≤ p) {x : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x R) φ) :
    ∃ C > 0, ∀ y ∈ (Metric.ball (0 : E) (R / 2) \ {0}) ∩
        gradQuadCone (iteratedFDerivSupNorm 2 (Metric.ball x R) φ) (∇ φ x),
      |symmSecondDiffPLap p φ x y -
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
            ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤
        C * (1 + (p - 3) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 4)) * ‖y‖ ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_abs_symmSecondDiffPLap_sub_hessian_cone_le_of_three_lt_four hp3 hR hφ
  refine ⟨C, hC_pos, fun y hy ↦ ?_⟩
  have hR2_pos : 0 < R / 2 :=
    (norm_nonneg y).trans_lt (by simpa [mem_ball_zero_iff] using hy.1.1)
  exact hC (Metric.mem_ball_self hR2_pos) hy

end CubicToQuarticPointwise

section CubicToQuarticAsymptotic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma integrable_and_sphere_dirWeight_le (hd : 1 ≤ Module.finrank ℝ E)
    {p m : ℝ} (hp3 : 3 ≤ p) (hp4 : p < 4) (hm : 0 < m) {v : E} (hv : m ≤ ‖v‖) :
    Measurable (fun z : E ↦ 1 + (p - 3) * |⟪v, z⟫_ℝ| ^ (p - 4)) ∧
      Integrable (fun u : Metric.sphere (0 : E) 1 ↦
          1 + (p - 3) * |⟪v, (u : E)⟫_ℝ| ^ (p - 4))
        (uniformSphereMeasure E) ∧
      (∫ u : Metric.sphere (0 : E) 1,
          (1 + (p - 3) * |⟪v, (u : E)⟫_ℝ| ^ (p - 4)) ∂uniformSphereMeasure E) ≤
        1 + (p - 3) * unitSphereProjMoment E (p - 4) * m ^ (p - 4) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  have hmeas : Measurable (fun z : E ↦ 1 + (p - 3) * |⟪v, z⟫_ℝ| ^ (p - 4)) :=
    measurable_const.add (measurable_const.mul
      ((continuous_const.inner continuous_id).abs.measurable.pow_const _))
  refine ⟨hmeas, ?_, ?_⟩
  · rcases eq_or_lt_of_le hp3 with rfl | hp3_gt
    · simp only [sub_self, zero_mul, add_zero]; exact integrable_const 1
    · have hv0 : v ≠ 0 := norm_pos_iff.mp (hm.trans_le hv)
      exact (integrable_const 1).add
        ((integrable_abs_inner_rpow_uniformSphereMeasure hd (by linarith) fun _ ↦ hv0).const_mul _)
  · rcases eq_or_lt_of_le hp3 with rfl | hp3_gt
    · simp [probReal_univ]
    · have hv0 : v ≠ 0 := norm_pos_iff.mp (hm.trans_le hv)
      have hint := integrable_abs_inner_rpow_uniformSphereMeasure (α := p - 4) hd (by linarith)
        fun _ ↦ hv0
      rw [integral_add (integrable_const 1) (hint.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul, integral_abs_inner_rpow_uniformSphereMeasure hd (by linarith)
          fun _ ↦ hv0]
      have hvm : ‖v‖ ^ (p - 4) ≤ m ^ (p - 4) :=
        Real.rpow_le_rpow_of_nonpos hm hv (by linarith)
      have hp3_pos : 0 ≤ p - 3 := by linarith
      have hmom_pos : 0 ≤ unitSphereProjMoment E (p - 4) :=
        (unitSphereProjMoment_pos hd (by linarith)).le
      have hmul : (p - 3) * unitSphereProjMoment E (p - 4) * ‖v‖ ^ (p - 4) ≤
          (p - 3) * unitSphereProjMoment E (p - 4) * m ^ (p - 4) :=
        mul_le_mul_of_nonneg_left hvm (mul_nonneg hp3_pos hmom_pos)
      linarith

omit [MeasurableSpace E] [BorelSpace E] in
private lemma k_mul_r_le_grad_div_sqrt_two {x₀ x : E} {R r : ℝ} {φ : E → ℝ}
    (hxR : x ∈ Metric.ball x₀ R) (hr : r < noncritRadius x₀ R φ) :
    iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ * r ≤ ‖∇ φ x‖ / Real.sqrt 2 := by
  set K₀ := iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ
  by_cases hK : K₀ = 0
  · simp only [hK, zero_mul]; positivity
  · have hK_pos : 0 < K₀ := lt_of_le_of_ne (iteratedFDerivSupNorm_nonneg 2 _ _) (Ne.symm hK)
    rw [noncritRadius_def, ite_eq_right hK] at hr
    have hr_le : r ≤ gradInfNorm (Metric.ball x₀ R) φ / (Real.sqrt 2 * K₀) :=
      hr.le.trans (min_le_left _ _)
    calc K₀ * r ≤ K₀ * (gradInfNorm (Metric.ball x₀ R) φ / (Real.sqrt 2 * K₀)) :=
          mul_le_mul_of_nonneg_left hr_le hK_pos.le
      _ = gradInfNorm (Metric.ball x₀ R) φ / Real.sqrt 2 := by field_simp [hK_pos.ne']
      _ ≤ ‖∇ φ x‖ / Real.sqrt 2 := div_le_div_of_nonneg_right (gradInfNorm_le hxR) (by positivity)

private lemma integrableOn_ball_neg_pLaplaceVec_sub {p : ℝ} (hp : 1 < p) {x₀ : E} {R : ℝ}
    {φ : E → ℝ} (hφ1 : IsBoundedContDiffOn 1 (Metric.ball x₀ R) φ) {x : E}
    (hx : x ∈ Metric.ball x₀ (R / 2)) {r : ℝ} (hrR : r < R / 2) :
    IntegrableOn (fun y : E ↦ pLaplaceVec p (φ (x - y) - φ x)) (Metric.ball (0 : E) r) volume := by
  have hmp : MeasurePreserving (fun y : E ↦ -y) volume volume := Measure.measurePreserving_neg _
  have hpre : (fun y : E ↦ -y) ⁻¹' Metric.ball (0 : E) r = Metric.ball (0 : E) r := by
    ext y; simp
  have hn := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg E).measurableEmbedding).mpr
    (integrableOn_ball_pLaplaceVec_sub_of_isBoundedContDiffOn hp hφ1 hx hrR)
  rw [hpre] at hn
  exact hn.congr_fun (fun y _ ↦ by simp [sub_eq_add_neg]) isOpen_ball.measurableSet

private lemma integrable_sphere_neg_pLaplaceVec_sub {p : ℝ} (hp : 1 < p) {x₀ : E} {R : ℝ}
    {φ : E → ℝ} (hφ1 : IsBoundedContDiffOn 1 (Metric.ball x₀ R) φ) {x : E}
    (hx : x ∈ Metric.ball x₀ (R / 2)) {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R / 2) :
    Integrable (fun u : Metric.sphere (0 : E) 1 ↦
        pLaplaceVec p (φ (x - r • (u : E)) - φ x)) (uniformSphereMeasure E) := by
  let negS : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ) fun z hz ↦ by simpa using hz
  have hmp : MeasurePreserving negS (uniformSphereMeasure E) (uniformSphereMeasure E) :=
    ⟨(LinearIsometryEquiv.neg ℝ).continuous.measurable.subtype_map _,
      (LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure⟩
  exact (hmp.integrable_comp_emb (Homeomorph.neg (Metric.sphere (0 : E) 1)
    |>.measurableEmbedding)).mpr
      (integrable_sphere_pLaplaceVec_sub_of_isBoundedContDiffOn hp hφ1 hx hr0 hrR) |>.congr
      (ae_of_all _ fun u ↦ by
        dsimp only [Function.comp_apply, negS]; rw [Subtype.map_coe]; simp [sub_eq_add_neg])

private lemma integrable_sphere_hessian_div (hd : 1 ≤ Module.finrank ℝ E) {p : ℝ} (hp : 1 < p)
    (φ : E → ℝ) (x : E) (hgrad : p < 2 → ∇ φ x ≠ 0) {r : ℝ} (hr0 : 0 < r) :
    Integrable (fun u : Metric.sphere (0 : E) 1 ↦
        (p - 1) * |⟪∇ φ x, r • (u : E)⟫_ℝ| ^ (p - 2) *
          ⟪hessianOperator φ x (r • (u : E)), r • (u : E)⟫_ℝ / ‖r • (u : E)‖ ^ p)
      (uniformSphereMeasure E) := by
  refine (integrable_pLaplace_hessian_uniformSphereMeasure hd hp (∇ φ x)
    (hessianOperator φ x) hgrad).congr (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hnorm : ‖r • (u : E)‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le]
  rw [hnorm, real_inner_smul_right, abs_mul, abs_of_nonneg hr0.le,
    Real.mul_rpow hr0.le (abs_nonneg _), map_smul, real_inner_smul_left,
    real_inner_smul_right]
  have hrp : r ^ (p - 2) * r ^ 2 = r ^ p := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr0]; congr 1; push_cast; ring
  symm
  rw [show (p - 1) * (r ^ (p - 2) * |⟪∇ φ x, (u : E)⟫_ℝ| ^ (p - 2)) *
        (r * (r * ⟪hessianOperator φ x (u : E), (u : E)⟫_ℝ)) =
      (r ^ (p - 2) * r ^ 2) * ((p - 1) * |⟪∇ φ x, (u : E)⟫_ℝ| ^ (p - 2) *
        ⟪hessianOperator φ x (u : E), (u : E)⟫_ℝ) by ring, hrp,
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hr0 p).ne']

/-- Nonlocal principal-value expansion `(Id134)` for `3 ≤ p < 4` away from critical points:
assuming `0 < gradInfNorm (ball x₀ R) φ`, there exists `C > 0` depending only on
`(s, p, E, ‖φ‖_{C_b^4}, gradInfNorm)` such that for all `0 < r < noncritRadius x₀ R φ` and
`x ∈ ball x₀ (R / 2)`, the principal-value integral on `ball 0 r` converges and approximates
`(2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x * r ^ (p * (1 - s))` within
`C * r ^ (2 + p * (1 - s))`. -/
theorem exists_pv_integral_ball_sub_classicalPLaplacian_le_of_three_lt_four
    (hd : 1 ≤ Module.finrank ℝ E) {s p : ℝ} (hs₁ : s < 1) (hp3 : 3 ≤ p) (hp4 : p < 4)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < noncritRadius x₀ R φ →
      ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
        IntegrableOn (fun y : E ↦
            symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
          (Metric.ball (0 : E) r) volume ∧
          Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
              pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
            (𝓝[>] 0)
            (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
              symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
          |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
                symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
              (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x *
                r ^ (p * (1 - s))| ≤
            C * r ^ (2 + p * (1 - s)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  set d : ℕ := Module.finrank ℝ E
  set m : ℝ := gradInfNorm (Metric.ball x₀ R) φ
  set M : ℝ := boundedContDiffNorm 4 (Metric.ball x₀ R) φ
  set K₀ : ℝ := iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ
  obtain ⟨B₁, hB₁_pos, hB₁⟩ :=
    exists_abs_symmSecondDiffPLap_sub_hessian_cone_le_of_three_lt_four hp3 hR hφ
  obtain ⟨B₂, hB₂_pos, hB₂⟩ :=
    exists_abs_symmSecondDiffPLap_sub_hessian_le_of_three_le_four hp3 hp4.le hR hφ
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hp1 : 1 < p := by linarith
  have hσ_pos : 0 < (volume : Measure E).toSphere.real Set.univ := toSphere_real_univ_pos hd
  let K_dir : ℝ := 1 + (p - 3) * unitSphereProjMoment E (p - 4) * m ^ (p - 4)
  have hK_dir_pos : 0 < K_dir := by
    dsimp only [K_dir]
    rcases eq_or_lt_of_le hp3 with rfl | hp3_gt
    · norm_num
    · have : 0 < p - 3 := sub_pos.mpr hp3_gt
      have : 0 < unitSphereProjMoment E (p - 4) := unitSphereProjMoment_pos hd (by linarith)
      have : 0 < m ^ (p - 4) := Real.rpow_pos_of_pos hgrad _
      positivity
  let β_compl : ℝ := (p - 2) - ((d : ℝ) - (1 - s) * p)
  have hβ_compl : -(d : ℝ) < β_compl := by dsimp [β_compl]; nlinarith
  have hC_compl_pos : 0 < coneComplBallConst E β_compl := coneComplBallConst_pos hd hβ_compl
  have hM_nn : 0 ≤ M := boundedContDiffNorm_nonneg 4 _ _
  let C_tot : ℝ := (1 / 2) * (B₁ * ((volume : Measure E).toSphere.real Set.univ /
      (2 + p * (1 - s))) * K_dir + B₂ * coneComplBallConst E β_compl * (M / m)) + 1
  have hC_tot_pos : 0 < C_tot := by
    have : 0 < 2 + p * (1 - s) := by nlinarith
    dsimp [C_tot]; positivity
  refine ⟨C_tot, hC_tot_pos, fun {r} hr0 hr_nc {x} hx ↦ ?_⟩
  have hrR : r < R / 2 := hr_nc.trans_le (noncritRadius_le_half x₀ R φ)
  have hR0 : 0 < R := by linarith
  have hxR : x ∈ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith) hx
  have hmv : m ≤ ‖∇ φ x‖ := gradInfNorm_le hxR
  have hv0 : ∇ φ x ≠ 0 := norm_pos_iff.mp (hgrad.trans_le hmv)
  have hKr : K₀ * r ≤ ‖∇ φ x‖ / Real.sqrt 2 := k_mul_r_le_grad_div_sqrt_two hxR hr_nc
  have hK₀_le_M : K₀ ≤ M := iteratedFDerivSupNorm_le_boundedContDiffNorm _ _ (by norm_num)
  have hquot_le : K₀ / ‖∇ φ x‖ ≤ M / m :=
    (div_le_div_of_nonneg_right hK₀_le_M (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left hM_nn hgrad hmv)
  set α : ℝ := (d : ℝ) - (1 - s) * p
  obtain ⟨hint_g, hpv_tendsto, _⟩ := integrableOn_and_pv_sub_classicalPLaplacian_le_of_pointwise
    (γ := p - 2) (B := B₂) hd hs₁ hp1 (by nlinarith) (hφ.of_le (by norm_num)) hx hr0 hrR
    (fun hp2 ↦ absurd hp2 (by linarith)) fun y hy ↦
      hB₂ hx ⟨Metric.ball_subset_ball hrR.le hy.1, hy.2⟩
  refine ⟨hint_g, hpv_tendsto, ?_⟩
  let g : E → ℝ := fun y ↦ symmSecondDiffPLap p φ x y / ‖y‖ ^ α
  let h : E → ℝ := fun y ↦
    ((p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p) / ‖y‖ ^ α
  have hpow_ae : ∀ᵐ y ∂(volume : Measure E),
      ‖y‖ ^ p * ‖y‖ ^ α = ‖y‖ ^ ((d : ℝ) + s * p) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with y hy
    rw [← Real.rpow_add (norm_pos_iff.mpr hy)]; congr 1; dsimp [α]; ring
  have hint_h : IntegrableOn h (Metric.ball (0 : E) r) volume := by
    refine (integrableOn_ball_pLaplace_hessian_div_norm hd hs₁ hp1 (∇ φ x)
      (hessianOperator φ x) (fun hp2 ↦ absurd hp2 (by linarith)) hr0).congr
      (ae_restrict_of_ae (hpow_ae.mono fun y hy ↦ by dsimp only [h]; rw [div_div, hy]))
  have hhess_val : (1 / 2) * (∫ y in Metric.ball (0 : E) r, h y) =
      (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x * r ^ (p * (1 - s)) := by
    have heq : (∫ y in Metric.ball (0 : E) r, h y) =
        ∫ y in Metric.ball (0 : E) r,
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ /
            ‖y‖ ^ ((d : ℝ) + s * p) :=
      setIntegral_congr_ae isOpen_ball.measurableSet
        (hpow_ae.mono fun y hy _ ↦ by dsimp only [h]; rw [div_div, hy])
    rw [heq, integral_ball_hessian_div_norm_eq_classicalPLaplacian hd hs₁ hp1 φ x
      (fun hp2 ↦ absurd hp2 (by linarith)) hr0]
    ring
  obtain ⟨hG_meas, hG_int, hG_le⟩ :=
    integrable_and_sphere_dirWeight_le hd hp3 hp4 hgrad hmv
  set Ω : Set E := gradQuadCone K₀ (∇ φ x)
  have hΩc : MeasurableSet Ωᶜ := (isOpen_gradQuadCone K₀ (∇ φ x)).measurableSet.compl
  let W₁ : E → ℝ := fun y ↦
    B₁ * ((1 + (p - 3) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 4)) * ‖y‖ ^ ((2 : ℝ) - α))
  let W₂ : E → ℝ := Ωᶜ.indicator fun y ↦ B₂ * ‖y‖ ^ β_compl
  have hint_W₁ : IntegrableOn W₁ (Metric.ball (0 : E) r) volume :=
    (integrableOn_ball_radial_mul_unit hd hG_meas hG_int hr0 (by dsimp [α]; nlinarith)).const_mul _
  have hint_W₂ : IntegrableOn W₂ (Metric.ball (0 : E) r) volume :=
    ((TauCeti.integrableOn_norm_rpow_ball hβ_compl).const_mul B₂).indicator hΩc
  have hmaj_ae : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : E) r),
      ‖g y - h y‖ ≤ W₁ y + W₂ y := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))] with y hyr hy0
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hyR2 : y ∈ Metric.ball (0 : E) (R / 2) \ {0} :=
      ⟨Metric.ball_subset_ball hrR.le hyr, hy0⟩
    have hp3_nn : 0 ≤ p - 3 := by linarith
    have hW₁_nn : 0 ≤ W₁ y :=
      mul_nonneg hB₁_pos.le (mul_nonneg (add_nonneg zero_le_one (mul_nonneg hp3_nn
        (Real.rpow_nonneg (abs_nonneg _) _))) (Real.rpow_nonneg hy_pos.le _))
    have hW₂_nn : 0 ≤ W₂ y :=
      indicator_nonneg (fun z _ ↦ mul_nonneg hB₂_pos.le (Real.rpow_nonneg (norm_nonneg z) _)) y
    dsimp only [g, h]
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
    by_cases hyΩ : y ∈ Ω
    · have hcone := hB₁ hx ⟨hyR2, hyΩ⟩
      have hdiv : |symmSecondDiffPLap p φ x y -
            (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| /
          ‖y‖ ^ α ≤ W₁ y := by
        calc _ ≤ (B₁ * (1 + (p - 3) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 4)) * ‖y‖ ^ 2) / ‖y‖ ^ α :=
              div_le_div_of_nonneg_right hcone (Real.rpow_nonneg hy_pos.le _)
          _ = W₁ y := by
              dsimp only [W₁]
              rw [mul_div_assoc, mul_assoc, ← Real.rpow_two, ← Real.rpow_sub hy_pos]
      linarith
    · have hglob := hB₂ hx hyR2
      have hW₂_eq : W₂ y = B₂ * ‖y‖ ^ β_compl := indicator_of_mem hyΩ _
      have hdiv : |symmSecondDiffPLap p φ x y -
            (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| /
          ‖y‖ ^ α ≤ W₂ y := by
        calc _ ≤ (B₂ * ‖y‖ ^ (p - 2)) / ‖y‖ ^ α :=
              div_le_div_of_nonneg_right hglob (Real.rpow_nonneg hy_pos.le _)
          _ = W₂ y := by
              rw [hW₂_eq, mul_div_assoc, ← Real.rpow_sub hy_pos]
      linarith
  have hint_W₁_le : (∫ y in Metric.ball (0 : E) r, W₁ y) ≤
      B₁ * ((volume : Measure E).toSphere.real Set.univ / (2 + p * (1 - s))) * K_dir *
        r ^ (2 + p * (1 - s)) := by
    dsimp only [W₁]
    rw [integral_const_mul,
      integral_ball_radial_mul_unit hd hG_meas hG_int hr0 (by dsimp [α]; nlinarith),
      show (d : ℝ) + ((2 : ℝ) - α) = 2 + p * (1 - s) by dsimp [α]; ring]
    have hpre_nn : 0 ≤ B₁ * ((volume : Measure E).toSphere.real Set.univ *
        (r ^ (2 + p * (1 - s)) / (2 + p * (1 - s)))) := by positivity
    calc B₁ * ((volume : Measure E).toSphere.real Set.univ *
            (r ^ (2 + p * (1 - s)) / (2 + p * (1 - s))) *
            ∫ u : Metric.sphere (0 : E) 1,
              (1 + (p - 3) * |⟪∇ φ x, (u : E)⟫_ℝ| ^ (p - 4)) ∂uniformSphereMeasure E)
        = (B₁ * ((volume : Measure E).toSphere.real Set.univ *
            (r ^ (2 + p * (1 - s)) / (2 + p * (1 - s))))) *
            ∫ u : Metric.sphere (0 : E) 1,
              (1 + (p - 3) * |⟪∇ φ x, (u : E)⟫_ℝ| ^ (p - 4)) ∂uniformSphereMeasure E := by ring
      _ ≤ (B₁ * ((volume : Measure E).toSphere.real Set.univ *
            (r ^ (2 + p * (1 - s)) / (2 + p * (1 - s))))) * K_dir :=
          mul_le_mul_of_nonneg_left hG_le hpre_nn
      _ = B₁ * ((volume : Measure E).toSphere.real Set.univ / (2 + p * (1 - s))) * K_dir *
            r ^ (2 + p * (1 - s)) := by ring
  have hr_le_one : r ≤ 1 := by linarith
  have hint_W₂_le : (∫ y in Metric.ball (0 : E) r, W₂ y) ≤
      B₂ * coneComplBallConst E β_compl * (M / m) * r ^ (2 + p * (1 - s)) := by
    dsimp only [W₂]
    rw [setIntegral_indicator hΩc, ← Set.sdiff_eq, integral_const_mul]
    have hc := integral_norm_rpow_ball_sdiff_gradQuadCone_le hd hβ_compl
      (iteratedFDerivSupNorm_nonneg 2 _ _) hr0 hv0 hKr
    have hexp_eq : (d : ℝ) + 1 + β_compl = p - 1 + p * (1 - s) := by dsimp [β_compl]; ring
    have hr_pow : r ^ (p - 1 + p * (1 - s)) ≤ r ^ (2 + p * (1 - s)) :=
      Real.rpow_le_rpow_of_exponent_ge hr0 hr_le_one (by linarith)
    rw [hexp_eq] at hc
    calc B₂ * (∫ y in Metric.ball (0 : E) r \ Ω, ‖y‖ ^ β_compl)
        ≤ B₂ * (coneComplBallConst E β_compl * (K₀ / ‖∇ φ x‖) *
            r ^ (p - 1 + p * (1 - s))) := mul_le_mul_of_nonneg_left hc hB₂_pos.le
      _ ≤ B₂ * (coneComplBallConst E β_compl * (M / m) * r ^ (2 + p * (1 - s))) := by
          refine mul_le_mul_of_nonneg_left ?_ hB₂_pos.le
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hquot_le hC_compl_pos.le)
            hr_pow (Real.rpow_nonneg hr0.le _) (by positivity)
      _ = B₂ * coneComplBallConst E β_compl * (M / m) * r ^ (2 + p * (1 - s)) := by ring
  rw [← hhess_val, ← mul_sub, ← integral_sub hint_g hint_h, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), ← Real.norm_eq_abs]
  have hle : ‖∫ y in Metric.ball (0 : E) r, g y - h y‖ ≤
      B₁ * ((volume : Measure E).toSphere.real Set.univ / (2 + p * (1 - s))) * K_dir *
          r ^ (2 + p * (1 - s)) +
        B₂ * coneComplBallConst E β_compl * (M / m) * r ^ (2 + p * (1 - s)) := by
    have h1 : ‖∫ y in Metric.ball (0 : E) r, g y - h y‖ ≤
        ∫ y in Metric.ball (0 : E) r, W₁ y + W₂ y :=
      (norm_integral_le_integral_norm _).trans
        (integral_mono_ae (hint_g.sub hint_h).norm (hint_W₁.add hint_W₂) hmaj_ae)
    have h2 : (∫ y in Metric.ball (0 : E) r, W₁ y + W₂ y) =
        (∫ y in Metric.ball (0 : E) r, W₁ y) + ∫ y in Metric.ball (0 : E) r, W₂ y :=
      integral_add hint_W₁ hint_W₂
    linarith [h1, h2, hint_W₁_le, hint_W₂_le]
  have hC_ge : (1 / 2) * (B₁ * ((volume : Measure E).toSphere.real Set.univ /
      (2 + p * (1 - s))) * K_dir + B₂ * coneComplBallConst E β_compl * (M / m)) ≤ C_tot := by
    dsimp [C_tot]; linarith
  calc (1 / 2 : ℝ) * ‖∫ y in Metric.ball (0 : E) r, g y - h y‖
      ≤ (1 / 2) * (B₁ * ((volume : Measure E).toSphere.real Set.univ /
          (2 + p * (1 - s))) * K_dir + B₂ * coneComplBallConst E β_compl * (M / m)) *
          r ^ (2 + p * (1 - s)) := by
        calc (1 / 2 : ℝ) * ‖∫ y in Metric.ball (0 : E) r, g y - h y‖
            ≤ (1 / 2) * (B₁ * ((volume : Measure E).toSphere.real Set.univ /
                  (2 + p * (1 - s))) * K_dir * r ^ (2 + p * (1 - s)) +
                B₂ * coneComplBallConst E β_compl * (M / m) * r ^ (2 + p * (1 - s))) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = _ := by ring
    _ ≤ C_tot * r ^ (2 + p * (1 - s)) :=
        mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hr0.le _)

/-- Local sphere and ball quadratic expansions `(Id234)` for `3 ≤ p < 4` away from critical points
(with constant independent of `s`). -/
theorem exists_asympExpPLap_sub_classicalPLaplacian_le_of_three_lt_four
    (hd : 1 ≤ Module.finrank ℝ E) {p : ℝ} (hp3 : 3 ≤ p) (hp4 : p < 4)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < noncritRadius x₀ R φ →
      ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
        |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ 2 ∧
          |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  set d : ℕ := Module.finrank ℝ E
  set m : ℝ := gradInfNorm (Metric.ball x₀ R) φ
  set M : ℝ := boundedContDiffNorm 4 (Metric.ball x₀ R) φ
  set K₀ : ℝ := iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ
  obtain ⟨B₁, hB₁_pos, hB₁⟩ :=
    exists_abs_symmSecondDiffPLap_sub_hessian_cone_le_of_three_lt_four hp3 hR hφ
  obtain ⟨B₂, hB₂_pos, hB₂⟩ :=
    exists_abs_symmSecondDiffPLap_sub_hessian_le_of_three_le_four hp3 hp4.le hR hφ
  have hp1 : 1 < p := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have ha_pos : 0 < asympExpPLapConst p E := asympExpPLapConst_pos hd (by linarith)
  let K_dir : ℝ := 1 + (p - 3) * unitSphereProjMoment E (p - 4) * m ^ (p - 4)
  have hK_dir_pos : 0 < K_dir := by
    dsimp only [K_dir]
    rcases eq_or_lt_of_le hp3 with rfl | hp3_gt
    · norm_num
    · have : 0 < p - 3 := sub_pos.mpr hp3_gt
      have : 0 < unitSphereProjMoment E (p - 4) := unitSphereProjMoment_pos hd (by linarith)
      have : 0 < m ^ (p - 4) := Real.rpow_pos_of_pos hgrad _
      positivity
  have hM_nn : 0 ≤ M := boundedContDiffNorm_nonneg 4 _ _
  have hcap_pos : 0 < sphereCapConst E := sphereCapConst_pos E
  let C_sph : ℝ := asympExpPLapConst p E * (B₁ * K_dir + B₂ * sphereCapConst E * (M / m)) + 1
  let C_ball : ℝ := ((p + (d : ℝ)) * asympExpPLapConst p E / (d : ℝ)) *
      (B₁ * ((d : ℝ) / ((d : ℝ) + p + 2)) * K_dir +
        B₂ * (((d : ℝ) * sphereCapConst E) / ((d : ℝ) + 2 * p - 1)) * (M / m)) + 1
  have hC_sph_pos : 0 < C_sph := by dsimp [C_sph]; positivity
  have hC_ball_pos : 0 < C_ball := by
    have hp3_nn : 0 ≤ p - 3 := by linarith
    have hden1 : 0 < (d : ℝ) + p + 2 := by linarith
    have hden2 : 0 < (d : ℝ) + 2 * p - 1 := by linarith
    dsimp [C_ball]; positivity
  refine ⟨max C_sph C_ball, lt_max_of_lt_left hC_sph_pos, fun {r} hr0 hr_nc {x} hx ↦ ?_⟩
  have hrR : r < R / 2 := hr_nc.trans_le (noncritRadius_le_half x₀ R φ)
  have hR0 : 0 < R := by linarith
  have hxR : x ∈ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith) hx
  have hmv : m ≤ ‖∇ φ x‖ := gradInfNorm_le hxR
  have hv0 : ∇ φ x ≠ 0 := norm_pos_iff.mp (hgrad.trans_le hmv)
  have hKr : K₀ * r ≤ ‖∇ φ x‖ / Real.sqrt 2 := k_mul_r_le_grad_div_sqrt_two hxR hr_nc
  have hK₀_le_M : K₀ ≤ M := iteratedFDerivSupNorm_le_boundedContDiffNorm _ _ (by norm_num)
  have hquot_le : K₀ / ‖∇ φ x‖ ≤ M / m :=
    (div_le_div_of_nonneg_right hK₀_le_M (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left hM_nn hgrad hmv)
  have hr_le_one : r ≤ 1 := by linarith
  have hr_p1_le_sq : r ^ (p - 1) ≤ r ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hr0 hr_le_one (by linarith)
  obtain ⟨hG_meas, hG_int, hG_le⟩ :=
    integrable_and_sphere_dirWeight_le hd hp3 hp4 hgrad hmv
  set Ω : Set E := gradQuadCone K₀ (∇ φ x)
  have hΩc : MeasurableSet Ωᶜ := (isOpen_gradQuadCone K₀ (∇ φ x)).measurableSet.compl
  have hφ1 : IsBoundedContDiffOn 1 (Metric.ball x₀ R) φ := hφ.of_le (by norm_num)
  have hp3_nn : 0 ≤ p - 3 := by linarith
  constructor
  · have hint_sph_pos := integrable_sphere_pLaplaceVec_sub_of_isBoundedContDiffOn
      hp1 hφ1 hx hr0.le hrR
    have hint_sph_neg := integrable_sphere_neg_pLaplaceVec_sub hp1 hφ1 hx hr0.le hrR
    have hint_sym_sph : Integrable (fun u : Metric.sphere (0 : E) 1 ↦
        symmSecondDiffPLap p φ x (r • (u : E))) (uniformSphereMeasure E) := by
      refine ((hint_sph_pos.add hint_sph_neg).div_const (r ^ p)).congr (ae_of_all _ fun u ↦ ?_)
      simp [symmSecondDiffPLap_def, norm_smul, norm_eq_of_mem_sphere u,
        Real.norm_of_nonneg hr0.le]
    have hint_hess_sph := integrable_sphere_hessian_div hd hp1 φ x
      (fun hp2 ↦ absurd hp2 (by linarith)) hr0
    let S_compl : Set (Metric.sphere (0 : E) 1) := {u | r • (u : E) ∉ Ω}
    have hS_meas : MeasurableSet S_compl :=
      ((isOpen_gradQuadCone K₀ (∇ φ x)).preimage
        (continuous_const.smul continuous_subtype_val)).measurableSet.compl
    let U₁ : Metric.sphere (0 : E) 1 → ℝ := fun u ↦
      (B₁ * r ^ 2) * (1 + (p - 3) * |⟪∇ φ x, (u : E)⟫_ℝ| ^ (p - 4))
    let U₂ : Metric.sphere (0 : E) 1 → ℝ := fun u ↦ (B₂ * r ^ (p - 2)) * S_compl.indicator 1 u
    have hint_U₁ : Integrable U₁ (uniformSphereMeasure E) := hG_int.const_mul _
    have hint_U₂ : Integrable U₂ (uniformSphereMeasure E) :=
      ((integrable_const (1 : ℝ)).indicator hS_meas).const_mul _
    have hpt_sph : ∀ u : Metric.sphere (0 : E) 1,
        ‖symmSecondDiffPLap p φ x (r • (u : E)) -
            (p - 1) * |⟪∇ φ x, r • (u : E)⟫_ℝ| ^ (p - 2) *
              ⟪hessianOperator φ x (r • (u : E)), r • (u : E)⟫_ℝ / ‖r • (u : E)‖ ^ p‖ ≤
          U₁ u + U₂ u := fun u ↦ by
      have hnorm : ‖r • (u : E)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le]
      have hyR2 : r • (u : E) ∈ Metric.ball (0 : E) (R / 2) \ {0} :=
        ⟨by simp [hnorm, hrR], by intro h0; rw [h0, norm_zero] at hnorm; linarith⟩
      have hdir : ‖r • (u : E)‖⁻¹ • (r • (u : E)) = (u : E) := by
        rw [hnorm, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
      have hU₁_nn : 0 ≤ U₁ u := mul_nonneg (mul_nonneg hB₁_pos.le (sq_nonneg r))
        (add_nonneg zero_le_one (mul_nonneg hp3_nn (Real.rpow_nonneg (abs_nonneg _) _)))
      have hU₂_nn : 0 ≤ U₂ u := mul_nonneg (by positivity)
        (indicator_nonneg (fun _ _ ↦ zero_le_one) u)
      rw [Real.norm_eq_abs]
      by_cases huΩ : r • (u : E) ∈ Ω
      · have h1 := hB₁ hx ⟨hyR2, huΩ⟩
        rw [hdir, hnorm] at h1
        rw [hnorm]
        have h1' : B₁ * (1 + (p - 3) * |⟪∇ φ x, (u : E)⟫_ℝ| ^ (p - 4)) * r ^ 2 = U₁ u := by
          dsimp [U₁]; ring
        linarith
      · have h2 := hB₂ hx hyR2
        rw [hnorm] at h2
        rw [hnorm]
        have huS : u ∈ S_compl := huΩ
        have h2' : B₂ * r ^ (p - 2) = U₂ u := by
          dsimp [U₂]; rw [indicator_of_mem huS, Pi.one_apply, mul_one]
        linarith
    rw [asympExpPLapSphere_eq_half_symm hr0 x hint_sph_pos,
      ← asympExpPLapConst_mul_sphere_hessian_div_eq_classicalPLaplacian hd hp1 φ x
        (fun hp2 ↦ absurd hp2 (by linarith)) hr0,
      ← mul_sub, ← integral_sub hint_sym_sph hint_hess_sph, abs_mul, abs_of_nonneg ha_pos.le,
      ← Real.norm_eq_abs]
    have hU₁_int_le : (∫ u, U₁ u ∂uniformSphereMeasure E) ≤ B₁ * K_dir * r ^ 2 := by
      dsimp only [U₁]; rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hG_le (by positivity)).trans_eq (by ring)
    have hU₂_int_le : (∫ u, U₂ u ∂uniformSphereMeasure E) ≤
        B₂ * sphereCapConst E * (M / m) * r ^ 2 := by
      dsimp only [U₂]; rw [integral_const_mul]
      have hcap := integral_indicator_notMem_gradQuadCone_uniformSphereMeasure_le hd
        (iteratedFDerivSupNorm_nonneg 2 _ _) hr0 hv0 hKr
      calc (B₂ * r ^ (p - 2)) * ∫ u, S_compl.indicator 1 u ∂uniformSphereMeasure E
          ≤ (B₂ * r ^ (p - 2)) * (sphereCapConst E * (K₀ / ‖∇ φ x‖) * r) :=
            mul_le_mul_of_nonneg_left hcap (by positivity)
        _ = B₂ * ((sphereCapConst E * (K₀ / ‖∇ φ x‖)) * (r ^ (p - 2) * r ^ 1)) := by
            rw [pow_one]; ring
        _ = B₂ * ((sphereCapConst E * (K₀ / ‖∇ φ x‖)) * r ^ (p - 1)) := by
            rw [rpow_mul_pow_of_nonneg hr0.le one_ne_zero (by push_cast; linarith)]
            push_cast; ring_nf
        _ ≤ B₂ * ((sphereCapConst E * (M / m)) * r ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hB₂_pos.le
            exact mul_le_mul (mul_le_mul_of_nonneg_left hquot_le hcap_pos.le)
              hr_p1_le_sq (Real.rpow_nonneg hr0.le _)
              (mul_nonneg hcap_pos.le (div_nonneg hM_nn hgrad.le))
        _ = B₂ * sphereCapConst E * (M / m) * r ^ 2 := by ring
    have hle : ‖∫ u, (symmSecondDiffPLap p φ x (r • (u : E)) -
          (p - 1) * |⟪∇ φ x, r • (u : E)⟫_ℝ| ^ (p - 2) *
            ⟪hessianOperator φ x (r • (u : E)), r • (u : E)⟫_ℝ / ‖r • (u : E)‖ ^ p)
          ∂uniformSphereMeasure E‖ ≤
        B₁ * K_dir * r ^ 2 + B₂ * sphereCapConst E * (M / m) * r ^ 2 := by
      have h1 : ‖∫ u, (symmSecondDiffPLap p φ x (r • (u : E)) -
            (p - 1) * |⟪∇ φ x, r • (u : E)⟫_ℝ| ^ (p - 2) *
              ⟪hessianOperator φ x (r • (u : E)), r • (u : E)⟫_ℝ / ‖r • (u : E)‖ ^ p)
            ∂uniformSphereMeasure E‖ ≤ ∫ u, U₁ u + U₂ u ∂uniformSphereMeasure E :=
        (norm_integral_le_integral_norm _).trans
          (integral_mono (hint_sym_sph.sub hint_hess_sph).norm (hint_U₁.add hint_U₂) hpt_sph)
      have h2 : (∫ u, U₁ u + U₂ u ∂uniformSphereMeasure E) =
          (∫ u, U₁ u ∂uniformSphereMeasure E) + ∫ u, U₂ u ∂uniformSphereMeasure E :=
        integral_add hint_U₁ hint_U₂
      linarith [h1, h2, hU₁_int_le, hU₂_int_le]
    have hC_ge : asympExpPLapConst p E * (B₁ * K_dir + B₂ * sphereCapConst E * (M / m)) ≤
        max C_sph C_ball := by
      have hc1 : asympExpPLapConst p E * (B₁ * K_dir + B₂ * sphereCapConst E * (M / m)) ≤ C_sph :=
        by dsimp [C_sph]; linarith
      exact hc1.trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left hle ha_pos.le).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hC_ge (sq_nonneg r)))
  · have hint_ball_pos := integrableOn_ball_pLaplaceVec_sub_of_isBoundedContDiffOn hp1 hφ1 hx hrR
    have hint_ball_neg := integrableOn_ball_neg_pLaplaceVec_sub hp1 hφ1 hx hrR
    let G₁ : E → ℝ := fun y ↦ ‖y‖ ^ p * symmSecondDiffPLap p φ x y
    let G₂ : E → ℝ := fun y ↦ (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ
    have hint_G₁ : IntegrableOn G₁ (Metric.ball (0 : E) r) volume := by
      refine (hint_ball_pos.add hint_ball_neg).congr (ae_restrict_of_ae ?_)
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with y hy
      dsimp only [G₁]; rw [Pi.add_apply, symmSecondDiffPLap_def]
      exact (mul_div_cancel₀ _ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) p).ne').symm
    have hint_G₂ : IntegrableOn G₂ (Metric.ball (0 : E) r) volume :=
      integrableOn_ball_pLaplace_hessian hd hp1 (∇ φ x) (hessianOperator φ x)
        (fun hp2 ↦ absurd hp2 (by linarith)) hr0
    let V₁ : E → ℝ := fun y ↦
      B₁ * ((1 + (p - 3) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 4)) * ‖y‖ ^ (p + 2))
    let V₂ : E → ℝ := Ωᶜ.indicator fun y ↦ B₂ * ‖y‖ ^ (2 * p - 2)
    have hint_V₁ : IntegrableOn V₁ (Metric.ball (0 : E) r) volume :=
      (integrableOn_ball_radial_mul_unit hd hG_meas hG_int hr0 (by linarith)).const_mul _
    have hint_V₂ : IntegrableOn V₂ (Metric.ball (0 : E) r) volume :=
      ((TauCeti.integrableOn_norm_rpow_ball (by linarith)).const_mul B₂).indicator hΩc
    have hdiff_ae : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : E) r),
        ‖G₁ y - G₂ y‖ ≤ V₁ y + V₂ y := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))] with y hyr hy0
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hyR2 : y ∈ Metric.ball (0 : E) (R / 2) \ {0} :=
        ⟨Metric.ball_subset_ball hrR.le hyr, hy0⟩
      have hV₁_nn : 0 ≤ V₁ y :=
        mul_nonneg hB₁_pos.le (mul_nonneg (add_nonneg zero_le_one (mul_nonneg hp3_nn
          (Real.rpow_nonneg (abs_nonneg _) _))) (Real.rpow_nonneg hy_pos.le _))
      have hV₂_nn : 0 ≤ V₂ y :=
        indicator_nonneg (fun z _ ↦ mul_nonneg hB₂_pos.le (Real.rpow_nonneg (norm_nonneg z) _)) y
      have hG₂_eq : G₂ y = ‖y‖ ^ p * (G₂ y / ‖y‖ ^ p) :=
        (mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy_pos p).ne').symm
      rw [Real.norm_eq_abs, hG₂_eq]; dsimp only [G₁, G₂]
      rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
      by_cases hyΩ : y ∈ Ω
      · have h1 := hB₁ hx ⟨hyR2, hyΩ⟩
        have hprod : ‖y‖ ^ p * |symmSecondDiffPLap p φ x y -
              (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤
            V₁ y := by
          calc _ ≤ ‖y‖ ^ p * (B₁ * (1 + (p - 3) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 4)) * ‖y‖ ^ 2) :=
                mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hy_pos.le _)
            _ = V₁ y := by
                dsimp [V₁]
                rw [show ‖y‖ ^ p * (B₁ * (1 + (p - 3) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 4)) *
                      ‖y‖ ^ 2) =
                    B₁ * ((1 + (p - 3) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 4)) *
                      (‖y‖ ^ p * ‖y‖ ^ 2)) by ring,
                  rpow_mul_pow_of_nonneg hy_pos.le (by norm_num) (by push_cast; linarith)]
                push_cast; rfl
        linarith
      · have h2 := hB₂ hx hyR2
        have hV₂_eq : V₂ y = B₂ * ‖y‖ ^ (2 * p - 2) := indicator_of_mem hyΩ _
        have hprod : ‖y‖ ^ p * |symmSecondDiffPLap p φ x y -
              (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤
            V₂ y := by
          calc _ ≤ ‖y‖ ^ p * (B₂ * ‖y‖ ^ (p - 2)) :=
                mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hy_pos.le _)
            _ = V₂ y := by
                rw [hV₂_eq, mul_left_comm, ← Real.rpow_add hy_pos,
                  show p + (p - 2) = 2 * p - 2 by ring]
        linarith
    set C_pre : ℝ := ((p + (d : ℝ)) * asympExpPLapConst p E) / ((d : ℝ) * r ^ p)
    have hC_pre_pos : 0 < C_pre := div_pos (mul_pos (by linarith) ha_pos)
      (mul_pos hd_pos (Real.rpow_pos_of_pos hr0 p))
    have hvol_r := volume_real_ball_eq_toSphere_mul_rpow hd hr0
    have hvol_pos : 0 < (volume : Measure E).real (Metric.ball (0 : E) r) := by
      rw [hvol_r]
      exact mul_pos (div_pos (Real.rpow_pos_of_pos hr0 _) hd_pos) (toSphere_real_univ_pos hd)
    have hV₁_avg : ((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹ *
        (∫ y in Metric.ball (0 : E) r, V₁ y) ≤
        B₁ * ((d : ℝ) / ((d : ℝ) + p + 2)) * K_dir * r ^ (p + 2) := by
      dsimp only [V₁]
      rw [integral_const_mul,
        integral_ball_radial_mul_unit hd hG_meas hG_int hr0 (by linarith)]
      have h1 : (∫ u : Metric.sphere (0 : E) 1,
            (1 + (p - 3) * |⟪∇ φ x, (u : E)⟫_ℝ| ^ (p - 4)) ∂uniformSphereMeasure E) ≤ K_dir :=
        hG_le
      calc ((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹ *
              (B₁ * ((volume : Measure E).toSphere.real Set.univ *
                (r ^ ((d : ℝ) + (p + 2)) / ((d : ℝ) + (p + 2))) *
                ∫ u : Metric.sphere (0 : E) 1,
                  (1 + (p - 3) * |⟪∇ φ x, (u : E)⟫_ℝ| ^ (p - 4)) ∂uniformSphereMeasure E))
          ≤ ((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹ *
              (B₁ * ((volume : Measure E).toSphere.real Set.univ *
                (r ^ ((d : ℝ) + (p + 2)) / ((d : ℝ) + (p + 2))) * K_dir)) := by gcongr
        _ = B₁ * ((d : ℝ) / ((d : ℝ) + p + 2)) * K_dir * r ^ (p + 2) := by
            rw [hvol_r]; dsimp only [d]; dsimp only [d] at hd_pos
            rw [Real.rpow_add hr0]
            have hsig : (volume : Measure E).toSphere.real Set.univ ≠ 0 :=
              (toSphere_real_univ_pos hd).ne'
            have hrd : r ^ (Module.finrank ℝ E : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
            have hden : (Module.finrank ℝ E : ℝ) + p + 2 ≠ 0 := by linarith
            have hden' : (Module.finrank ℝ E : ℝ) + (p + 2) =
                (Module.finrank ℝ E : ℝ) + p + 2 := by ring
            rw [hden']
            field_simp [hd_pos.ne', hsig, hrd, hden]
    have hV₂_avg : ((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹ *
        (∫ y in Metric.ball (0 : E) r, V₂ y) ≤
        B₂ * (((d : ℝ) * sphereCapConst E) / ((d : ℝ) + 2 * p - 1)) * (M / m) * r ^ (p + 2) := by
      dsimp only [V₂]
      rw [setIntegral_indicator hΩc, ← Set.sdiff_eq, integral_const_mul, mul_left_comm]
      have havg := setAverage_norm_rpow_ball_sdiff_gradQuadCone_le hd (γ := 2 * p - 2)
        (by linarith) (iteratedFDerivSupNorm_nonneg 2 _ _) hr0 hv0 hKr
      have hexp1 : 1 + (2 * p - 2) = 2 * p - 1 := by ring
      have hexp2 : (d : ℝ) + 1 + (2 * p - 2) = (d : ℝ) + 2 * p - 1 := by ring
      have hr_pow : r ^ (2 * p - 1) ≤ r ^ (p + 2) :=
        Real.rpow_le_rpow_of_exponent_ge hr0 hr_le_one (by linarith)
      rw [hexp1, hexp2] at havg
      have hden_pos : 0 < (d : ℝ) + 2 * p - 1 := by linarith
      have hcoef_nn : 0 ≤ ((d : ℝ) * sphereCapConst E) / ((d : ℝ) + 2 * p - 1) :=
        div_nonneg (mul_nonneg hd_pos.le hcap_pos.le) hden_pos.le
      calc B₂ * (((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹ *
              ∫ y in Metric.ball (0 : E) r \ Ω, ‖y‖ ^ (2 * p - 2))
          ≤ B₂ * ((((d : ℝ) * sphereCapConst E) / ((d : ℝ) + 2 * p - 1)) *
              (K₀ / ‖∇ φ x‖) * r ^ (2 * p - 1)) := mul_le_mul_of_nonneg_left havg hB₂_pos.le
        _ ≤ B₂ * ((((d : ℝ) * sphereCapConst E) / ((d : ℝ) + 2 * p - 1)) *
              (M / m) * r ^ (p + 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ hB₂_pos.le
            exact mul_le_mul (mul_le_mul_of_nonneg_left hquot_le hcoef_nn)
              hr_pow (Real.rpow_nonneg hr0.le _) (mul_nonneg hcoef_nn (div_nonneg hM_nn hgrad.le))
        _ = B₂ * (((d : ℝ) * sphereCapConst E) / ((d : ℝ) + 2 * p - 1)) *
              (M / m) * r ^ (p + 2) := by ring
    rw [asympExpPLapBall_eq_half_symm x hint_ball_pos,
      ← asympExpPLapBall_hessian_div_rpow_eq_classicalPLaplacian hd hp1 φ x
        (fun hp2 ↦ absurd hp2 (by linarith)) hr0]
    change |C_pre * (⨍ y in Metric.ball (0 : E) r, G₁ y) -
        C_pre * (⨍ y in Metric.ball (0 : E) r, G₂ y)| ≤ _
    rw [← mul_sub, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, ← mul_sub,
      ← integral_sub hint_G₁ hint_G₂, abs_mul, abs_mul, abs_of_nonneg hC_pre_pos.le,
      abs_of_nonneg (inv_nonneg.mpr hvol_pos.le), ← Real.norm_eq_abs]
    have hle_int : ‖∫ y in Metric.ball (0 : E) r, G₁ y - G₂ y‖ ≤
        (∫ y in Metric.ball (0 : E) r, V₁ y) + ∫ y in Metric.ball (0 : E) r, V₂ y :=
      (norm_integral_le_integral_norm _).trans
        ((integral_mono_ae (hint_G₁.sub hint_G₂).norm (hint_V₁.add hint_V₂) hdiff_ae).trans_eq
          (integral_add hint_V₁ hint_V₂))
    have havg_tot : ((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹ *
        ‖∫ y in Metric.ball (0 : E) r, G₁ y - G₂ y‖ ≤
        (B₁ * ((d : ℝ) / ((d : ℝ) + p + 2)) * K_dir +
          B₂ * (((d : ℝ) * sphereCapConst E) / ((d : ℝ) + 2 * p - 1)) * (M / m)) *
          r ^ (p + 2) := by
      calc ((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹ *
              ‖∫ y in Metric.ball (0 : E) r, G₁ y - G₂ y‖
          ≤ ((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹ *
              ((∫ y in Metric.ball (0 : E) r, V₁ y) + ∫ y in Metric.ball (0 : E) r, V₂ y) :=
            mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hvol_pos.le)
        _ = ((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹ *
              (∫ y in Metric.ball (0 : E) r, V₁ y) +
            ((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹ *
              (∫ y in Metric.ball (0 : E) r, V₂ y) := mul_add _ _ _
        _ ≤ _ := (add_le_add hV₁_avg hV₂_avg).trans_eq (by ring)
    have hr_cancel : C_pre * r ^ (p + 2) =
        ((p + (d : ℝ)) * asympExpPLapConst p E / (d : ℝ)) * r ^ 2 := by
      dsimp only [C_pre]
      rw [Real.rpow_add hr0, Real.rpow_two]
      have hrp : r ^ p ≠ 0 := (Real.rpow_pos_of_pos hr0 p).ne'
      field_simp [hd_pos.ne', hrp]
    have hC_ge : ((p + (d : ℝ)) * asympExpPLapConst p E / (d : ℝ)) *
        (B₁ * ((d : ℝ) / ((d : ℝ) + p + 2)) * K_dir +
          B₂ * (((d : ℝ) * sphereCapConst E) / ((d : ℝ) + 2 * p - 1)) * (M / m)) ≤
        max C_sph C_ball := by
      have hc2 : ((p + (d : ℝ)) * asympExpPLapConst p E / (d : ℝ)) *
          (B₁ * ((d : ℝ) / ((d : ℝ) + p + 2)) * K_dir +
            B₂ * (((d : ℝ) * sphereCapConst E) / ((d : ℝ) + 2 * p - 1)) * (M / m)) ≤ C_ball := by
        dsimp [C_ball]; linarith
      exact hc2.trans (le_max_right _ _)
    calc C_pre * (((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹ *
            ‖∫ y in Metric.ball (0 : E) r, G₁ y - G₂ y‖)
        ≤ C_pre * ((B₁ * ((d : ℝ) / ((d : ℝ) + p + 2)) * K_dir +
            B₂ * (((d : ℝ) * sphereCapConst E) / ((d : ℝ) + 2 * p - 1)) * (M / m)) *
            r ^ (p + 2)) := mul_le_mul_of_nonneg_left havg_tot hC_pre_pos.le
      _ = ((p + (d : ℝ)) * asympExpPLapConst p E / (d : ℝ)) *
            (B₁ * ((d : ℝ) / ((d : ℝ) + p + 2)) * K_dir +
              B₂ * (((d : ℝ) * sphereCapConst E) / ((d : ℝ) + 2 * p - 1)) * (M / m)) * r ^ 2 := by
          rw [← mul_assoc, mul_right_comm C_pre, hr_cancel]; ring
      _ ≤ max C_sph C_ball * r ^ 2 := mul_le_mul_of_nonneg_right hC_ge (sq_nonneg r)

/-- Combined nonlocal principal-value `(Id134)` and local mean-value `(Id234)` quadratic expansion
rates for `3 ≤ p < 4` under `0 < gradInfNorm (ball x₀ R) φ`. -/
theorem asympExp_pv_and_local_error_le_of_three_lt_four
    (hd : 1 ≤ Module.finrank ℝ E) {s p : ℝ} (hs₁ : s < 1) (hp3 : 3 ≤ p) (hp4 : p < 4)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < noncritRadius x₀ R φ →
      ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
        Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
            pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
          (𝓝[>] 0)
          (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
            symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
          |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
                symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
              (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x *
                r ^ (p * (1 - s))| ≤ C * r ^ (2 + p * (1 - s)) ∧
          |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ 2 ∧
          |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_pv_integral_ball_sub_classicalPLaplacian_le_of_three_lt_four hd hs₁ hp3 hp4 hR hφ hgrad
  obtain ⟨C₂, _, hC₂⟩ :=
    exists_asympExpPLap_sub_classicalPLaplacian_le_of_three_lt_four hd hp3 hp4 hR hφ hgrad
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁_pos, fun {r} hr0 hr_nc {x} hx ↦ ?_⟩
  obtain ⟨_, hpv_tendsto, hpv_err⟩ := hC₁ hr0 hr_nc hx
  obtain ⟨hsph, hball⟩ := hC₂ hr0 hr_nc hx
  exact ⟨hpv_tendsto,
    hpv_err.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0.le _)),
    hsph.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg r)),
    hball.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg r))⟩

/-- Closure non-vanishing gradient corollary for `3 ≤ p < 4`: if `0 < R < 1`,
`φ ∈ C_b^4(ball x₀ R)`, and `∇ φ` is continuous and nowhere vanishing on `closure (ball x₀ R)`,
then `0 < noncritRadius x₀ R φ` and both `(Id134)` and `(Id234)` hold with quadratic error. -/
theorem asympExp_pv_and_local_error_le_of_three_lt_four_closure
    (hd : 1 ≤ Module.finrank ℝ E) {s p : ℝ} (hs₁ : s < 1) (hp3 : 3 ≤ p) (hp4 : p < 4)
    {x₀ : E} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hcont : ContinuousOn (∇ φ) (closure (Metric.ball x₀ R)))
    (hne : ∀ z ∈ closure (Metric.ball x₀ R), ∇ φ z ≠ 0) :
    0 < noncritRadius x₀ R φ ∧
      ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < noncritRadius x₀ R φ →
        ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
          Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
              pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
            (𝓝[>] 0)
            (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
              symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
            |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
                  symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
                (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x *
                  r ^ (p * (1 - s))| ≤ C * r ^ (2 + p * (1 - s)) ∧
            |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ 2 ∧
            |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ 2 := by
  have hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ :=
    gradInfNorm_pos_of_continuousOn_closure Metric.isBounded_ball
      (Metric.nonempty_ball.mpr hR0) hcont hne
  exact ⟨noncritRadius_pos hR0 hgrad,
    asympExp_pv_and_local_error_le_of_three_lt_four hd hs₁ hp3 hp4 hR1 hφ hgrad⟩

end CubicToQuarticAsymptotic

end Papers.arxiv_2303_02502
end
