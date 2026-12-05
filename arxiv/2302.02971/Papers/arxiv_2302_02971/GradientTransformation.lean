module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryn Elesedy, Marcus Hutter, "U-Clip:
   On-Average Unbiased Stochastic Gradient Clipping", arXiv:2302.02971 (v1),
   https://arxiv.org/abs/2302.02971. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02971.Defs

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder

/-!
# Gradient Transformation Regret Bounds (`arXiv:2302.02971v1`)

Pathwise algebraic telescoping bounds, expected average regret bounds, predictable sub-Gaussian
inner-product MGF and Hoeffding bounds, high-probability average regret bounds, asymptotic
vanishing-regret remarks, and a finite-probability counterexample to the missing-plus product
formula for additive gradient transformations in `arXiv:2302.02971v1`.

## Main declarations

- **Pathwise bounds**: `Papers.«arxiv-2302.02971».gradTransform_step_sub_le`,
  `Papers.«arxiv-2302.02971».gradTransform_avgRegret_le_star`,
  `Papers.«arxiv-2302.02971».gradTransform_sum_inner_sub_le`,
  `Papers.«arxiv-2302.02971».gradTransform_avgRegret_le_spade`.
- **Expected & MGF/Hoeffding bounds**: `Papers.«arxiv-2302.02971».gradTransform_expected_regret_le`,
  `Papers.«arxiv-2302.02971».isCondSubgaussianVec_condExp_inner_mgf_le`,
  `Papers.«arxiv-2302.02971».hasSubgaussianMGF_avg_inner_noise`,
  `Papers.«arxiv-2302.02971».measureReal_avg_inner_noise_neg_ge_le`,
  `Papers.«arxiv-2302.02971».measureReal_abs_avg_inner_noise_ge_le`.
- **High-probability bounds, errata & remarks**:
  `Papers.«arxiv-2302.02971».gradTransform_highProb_regret_le_sqrt_log`,
  `Papers.«arxiv-2302.02971».gradTransform_highProb_regret_le`,
  `Papers.«arxiv-2302.02971».exists_counterexample_gtlemma_item2_missing_plus`,
  `Papers.«arxiv-2302.02971».exists_unbounded_carry_zero_regret`,
  `Papers.«arxiv-2302.02971».tendsto_expected_regret_zero_of_sublinear_carry`.

## Source correspondence

- Pathwise `(\star)` & `(\spadesuit)` (`main.tex:1240-1319`): `gradTransform_step_sub_le`,
  `gradTransform_avgRegret_le_star`, `gradTransform_sum_inner_sub_le`,
  `gradTransform_avgRegret_le_spade`.
- Expected & high-probability bounds (`main.tex:566-615`, `1322-1376`):
  `gradTransform_expected_regret_le`, `isCondSubgaussianVec_condExp_inner_mgf_le`,
  `hasSubgaussianMGF_avg_inner_noise`, `measureReal_abs_avg_inner_noise_ge_le`,
  `gradTransform_highProb_regret_le_sqrt_log`, `gradTransform_highProb_regret_le`.
- Post-lemma remarks (`main.tex:624-636`): `exists_unbounded_carry_zero_regret`,
  `tendsto_expected_regret_zero_of_sublinear_carry`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_02971

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal NNReal Topology

/-! ### 1. Pathwise algebraic regret inequalities -/

private lemma sum_Icc_sub_succ {M : Type*} [AddCommGroup M] (a : ℕ → M) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (a t - a (t + 1)) = a 1 - a (T + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hT; induction k with
  | zero => simp
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1 + 1) = insert (k + 1 + 1) (Finset.Icc 1 (k + 1)) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ih (by omega)]; abel

/-- One-step pathwise subgradient and parallelogram inequality for `x_{t+1} = x_t - η • u_t`. -/
theorem gradTransform_step_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} {f : ℕ → E → ℝ} {η : ℝ} (hη : 0 < η) {x g u gbar : ℕ → E} {xStar : E}
    (hxStar : xStar ∈ X) {t : ℕ} (hx_step : x (t + 1) = x t - η • u t)
    (hgbar : gbar t ∈ Optimization.subdiffOn X (f t) (x t)) :
    f t (x t) - f t xStar ≤ ⟪g t - u t, x t - xStar⟫_ℝ +
      (1 / (2 * η)) * (‖x t - xStar‖ ^ 2 - ‖x (t + 1) - xStar‖ ^ 2) +
      (η / 2) * ‖u t‖ ^ 2 - ⟪g t - gbar t, x t - xStar⟫_ℝ := by
  have hxt : x t ∈ X := by
    by_contra h; exact Set.notMem_empty _ (Optimization.subdiffOn_of_notMem (f := f t) h ▸ hgbar)
  have hsub : f t (x t) - f t xStar ≤ ⟪gbar t, x t - xStar⟫_ℝ := by
    linarith [(Optimization.mem_subdiffOn_iff hxt).mp hgbar xStar hxStar,
      show -⟪gbar t, xStar - x t⟫_ℝ = ⟪gbar t, x t - xStar⟫_ℝ by rw [← inner_neg_right, neg_sub]]
  have hgbar_eq : ⟪gbar t, x t - xStar⟫_ℝ =
      ⟪g t - u t, x t - xStar⟫_ℝ + ⟪u t, x t - xStar⟫_ℝ - ⟪g t - gbar t, x t - xStar⟫_ℝ := by
    conv_lhs => rw [show gbar t = (g t - u t) + u t - (g t - gbar t) by abel]
    rw [inner_sub_left, inner_add_left]
  have hpara : ‖x (t + 1) - xStar‖ ^ 2 =
      η ^ 2 * ‖u t‖ ^ 2 + ‖x t - xStar‖ ^ 2 - 2 * (η * ⟪u t, x t - xStar⟫_ℝ) := by
    rw [show x (t + 1) - xStar = (x t - xStar) - η • u t by rw [hx_step]; abel, norm_sub_sq_real,
      norm_smul, Real.norm_of_nonneg hη.le, mul_pow, real_inner_smul_right, real_inner_comm]; ring
  have hquad : ⟪u t, x t - xStar⟫_ℝ =
      (1 / (2 * η)) * (‖x t - xStar‖ ^ 2 - ‖x (t + 1) - xStar‖ ^ 2) + (η / 2) * ‖u t‖ ^ 2 := by
    rw [hpara]; field_simp [hη.ne']; ring
  linarith

/-- Telescoped pathwise average regret bound over `t = 1, …, T` when `‖u_t‖ ≤ Γ_t`. -/
theorem gradTransform_avgRegret_le_star {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} {f : ℕ → E → ℝ} {η : ℝ} (hη : 0 < η) {T : ℕ} (hT : 1 ≤ T)
    {x g u Δ gbar : ℕ → E} {Γ : ℕ → ℝ} {xStar : E} (hxStar : xStar ∈ X)
    (htraj : IsGradTransformTraj η T x g u Δ)
    (hgbar : ∀ t ∈ Finset.Icc 1 T, gbar t ∈ Optimization.subdiffOn X (f t) (x t))
    (hu : ∀ t ∈ Finset.Icc 1 T, ‖u t‖ ≤ Γ t) :
    avgRegret f x xStar T ≤ (T : ℝ)⁻¹ * (∑ t ∈ Finset.Icc 1 T, ⟪g t - u t, x t - xStar⟫_ℝ) +
      ‖x 1 - xStar‖ ^ 2 / (2 * η * T) + (η / (2 * T)) * (∑ t ∈ Finset.Icc 1 T, Γ t ^ 2) -
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ⟪g t - gbar t, x t - xStar⟫_ℝ := by
  obtain ⟨_, hx_step, _⟩ := isGradTransformTraj_iff.mp htraj
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_step : ∑ t ∈ Finset.Icc 1 T, (f t (x t) - f t xStar) ≤
      (∑ t ∈ Finset.Icc 1 T, ⟪g t - u t, x t - xStar⟫_ℝ) +
        (1 / (2 * η)) * (‖x 1 - xStar‖ ^ 2 - ‖x (T + 1) - xStar‖ ^ 2) +
        (η / 2) * (∑ t ∈ Finset.Icc 1 T, ‖u t‖ ^ 2) -
        ∑ t ∈ Finset.Icc 1 T, ⟪g t - gbar t, x t - xStar⟫_ℝ := by
    refine (Finset.sum_le_sum fun t ht ↦
      gradTransform_step_sub_le (g := g) hη hxStar (hx_step t ht) (hgbar t ht)).trans_eq ?_
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_Icc_sub_succ (fun t ↦ ‖x t - xStar‖ ^ 2) hT]
  have h12 : 0 ≤ 1 / (2 * η) := by positivity
  have hsum_u := Finset.sum_le_sum fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hu t ht) 2
  have hsum_le : ∑ t ∈ Finset.Icc 1 T, (f t (x t) - f t xStar) ≤
      (∑ t ∈ Finset.Icc 1 T, ⟪g t - u t, x t - xStar⟫_ℝ) + (1 / (2 * η)) * ‖x 1 - xStar‖ ^ 2 +
        (η / 2) * (∑ t ∈ Finset.Icc 1 T, Γ t ^ 2) -
        ∑ t ∈ Finset.Icc 1 T, ⟪g t - gbar t, x t - xStar⟫_ℝ := by
    nlinarith [sq_nonneg ‖x (T + 1) - xStar‖]
  rw [avgRegret_def]
  refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hT_pos.le)).trans_eq ?_
  field_simp [hη.ne', hT_pos.ne']

/-- Summation-by-parts bound on `(1 / T) ∑_{t=1}^T ⟪g_t - u_t, x_t - x_*⟫` via carry norms. -/
theorem gradTransform_sum_inner_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η : ℝ} (hη : 0 < η) {T : ℕ} (hT : 1 ≤ T) {x g u Δ : ℕ → E} {Γ : ℕ → ℝ} (xStar : E)
    (htraj : IsGradTransformTraj η T x g u Δ) (hu : ∀ t ∈ Finset.Icc 1 T, ‖u t‖ ≤ Γ t) :
    (T : ℝ)⁻¹ * (∑ t ∈ Finset.Icc 1 T, ⟪g t - u t, x t - xStar⟫_ℝ) ≤
      (η / T) * (∑ t ∈ Finset.Icc 1 T, ‖Δ (t + 1)‖ * Γ t) +
        (η / T) * (∑ t ∈ Finset.Icc 1 T, ‖Δ (T + 1)‖ * Γ t) +
        ‖Δ (T + 1)‖ * ‖x 1 - xStar‖ / T := by
  obtain ⟨hΔ₁, hx_step, hΔ_step⟩ := isGradTransformTraj_iff.mp htraj
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have htel : ∀ m, 1 ≤ m → m ≤ T → ∑ t ∈ Finset.Icc 1 m, ⟪Δ (t + 1) - Δ t, x t - xStar⟫_ℝ =
      (∑ t ∈ Finset.Icc 1 m, ⟪Δ (t + 1), x t - x (t + 1)⟫_ℝ) +
        ⟪Δ (m + 1), x (m + 1) - xStar⟫_ℝ := by
    intro m hm1 hmT; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1; induction k with
    | zero => simp [hΔ₁, ← inner_add_right, sub_add_sub_cancel]
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1 + 1) = insert (k + 1 + 1) (Finset.Icc 1 (k + 1)) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih (by omega) (by omega)]
      linarith [show ⟪Δ (k + 3) - Δ (k + 2), x (k + 2) - xStar⟫_ℝ +
          ⟪Δ (k + 2), x (k + 2) - xStar⟫_ℝ = ⟪Δ (k + 3), x (k + 2) - x (k + 3)⟫_ℝ +
          ⟪Δ (k + 3), x (k + 3) - xStar⟫_ℝ by
        rw [inner_sub_left, sub_add_cancel, ← inner_add_right, sub_add_sub_cancel]]
  have hx_T1 : x (T + 1) - xStar = (x 1 - xStar) - η • ∑ t ∈ Finset.Icc 1 T, u t := by
    rw [gradTransform_iterate_eq_sub_sum htraj (t := T + 1) (by omega) le_rfl,
      show Finset.Ico 1 (T + 1) = Finset.Icc 1 T by
        ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]; abel
  have hid : ∑ t ∈ Finset.Icc 1 T, ⟪g t - u t, x t - xStar⟫_ℝ =
      η * (∑ t ∈ Finset.Icc 1 T, ⟪Δ (t + 1), u t⟫_ℝ) -
        η * (∑ t ∈ Finset.Icc 1 T, ⟪Δ (T + 1), u t⟫_ℝ) + ⟪Δ (T + 1), x 1 - xStar⟫_ℝ := by
    rw [Finset.sum_congr rfl fun t ht ↦ show ⟪g t - u t, x t - xStar⟫_ℝ =
      ⟪Δ (t + 1) - Δ t, x t - xStar⟫_ℝ by rw [show Δ (t + 1) - Δ t = g t - u t by
        rw [hΔ_step t ht]; abel], htel T hT le_rfl,
      show ∑ t ∈ Finset.Icc 1 T, ⟪Δ (t + 1), x t - x (t + 1)⟫_ℝ =
        η * ∑ t ∈ Finset.Icc 1 T, ⟪Δ (t + 1), u t⟫_ℝ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [show x t - x (t + 1) = η • u t by rw [hx_step t ht]; abel, real_inner_smul_right],
      hx_T1, inner_sub_right, real_inner_smul_right, inner_sum]; ring
  have hb1 : ∑ t ∈ Finset.Icc 1 T, ⟪Δ (t + 1), u t⟫_ℝ ≤ ∑ t ∈ Finset.Icc 1 T, ‖Δ (t + 1)‖ * Γ t :=
    Finset.sum_le_sum fun t ht ↦ (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hu t ht) (norm_nonneg _))
  have hb2 : -(∑ t ∈ Finset.Icc 1 T, ⟪Δ (T + 1), u t⟫_ℝ) ≤
      ∑ t ∈ Finset.Icc 1 T, ‖Δ (T + 1)‖ * Γ t := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [← inner_neg_right]; exact (real_inner_le_norm _ _).trans
      (by simpa [norm_neg] using mul_le_mul_of_nonneg_left (hu t ht) (norm_nonneg _))
  have hsum_le : ∑ t ∈ Finset.Icc 1 T, ⟪g t - u t, x t - xStar⟫_ℝ ≤
      η * (∑ t ∈ Finset.Icc 1 T, ‖Δ (t + 1)‖ * Γ t) +
        η * (∑ t ∈ Finset.Icc 1 T, ‖Δ (T + 1)‖ * Γ t) + ‖Δ (T + 1)‖ * ‖x 1 - xStar‖ := by
    rw [hid]; nlinarith [hb1, hb2, real_inner_le_norm (Δ (T + 1)) (x 1 - xStar)]
  refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hT_pos.le)).trans_eq ?_
  simp only [div_eq_inv_mul]; ring

/-- Combined pathwise regret bound substituting summation-by-parts into the telescoped bound. -/
theorem gradTransform_avgRegret_le_spade {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} {f : ℕ → E → ℝ} {η : ℝ} (hη : 0 < η) {T : ℕ} (hT : 1 ≤ T)
    {x g u Δ gbar : ℕ → E} {Γ : ℕ → ℝ} {xStar : E} (hxStar : xStar ∈ X)
    (htraj : IsGradTransformTraj η T x g u Δ)
    (hgbar : ∀ t ∈ Finset.Icc 1 T, gbar t ∈ Optimization.subdiffOn X (f t) (x t))
    (hu : ∀ t ∈ Finset.Icc 1 T, ‖u t‖ ≤ Γ t) :
    avgRegret f x xStar T ≤
      (η / T) * (∑ t ∈ Finset.Icc 1 T, ‖Δ (t + 1)‖ * Γ t) +
        (η / T) * (∑ t ∈ Finset.Icc 1 T, ‖Δ (T + 1)‖ * Γ t) +
        ‖Δ (T + 1)‖ * ‖x 1 - xStar‖ / T + ‖x 1 - xStar‖ ^ 2 / (2 * η * T) +
        (η / (2 * T)) * (∑ t ∈ Finset.Icc 1 T, Γ t ^ 2) -
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ⟪g t - gbar t, x t - xStar⟫_ℝ := by
  linarith [gradTransform_avgRegret_le_star hη hT hxStar htraj hgbar hu,
    gradTransform_sum_inner_sub_le hη hT xStar htraj hu]

private lemma spade_bound_of_carry_le {η : ℝ} (hη : 0 < η) {T : ℕ} (hT : 1 ≤ T)
    {c D Γ : ℕ → ℝ} (hD_mono : MonotoneOn D (Set.Icc 1 (T + 1)))
    (hc_le : ∀ t ∈ Finset.Icc 1 (T + 1), c t ≤ D t)
    (hΓ : ∀ t ∈ Finset.Icc 1 T, 0 ≤ Γ t) {r0 : ℝ} (hr0 : 0 ≤ r0) :
    (η / T) * (∑ t ∈ Finset.Icc 1 T, c (t + 1) * Γ t) +
        (η / T) * (∑ t ∈ Finset.Icc 1 T, c (T + 1) * Γ t) + c (T + 1) * r0 / T ≤
      (2 * η * D (T + 1) / T) * (∑ t ∈ Finset.Icc 1 T, Γ t) + (D (T + 1) / T) * r0 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT1 : T + 1 ∈ Finset.Icc 1 (T + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hsum1 : ∑ t ∈ Finset.Icc 1 T, c (t + 1) * Γ t ≤ D (T + 1) * ∑ t ∈ Finset.Icc 1 T, Γ t := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
    obtain ⟨ht_lo, ht_hi⟩ := Finset.mem_Icc.mp ht
    have ht1 : t + 1 ∈ Finset.Icc 1 (T + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact mul_le_mul_of_nonneg_right ((hc_le (t + 1) ht1).trans
      (hD_mono (Finset.mem_Icc.mp ht1) (Finset.mem_Icc.mp hT1) (by omega))) (hΓ t ht)
  have hsum2 : ∑ t ∈ Finset.Icc 1 T, c (T + 1) * Γ t ≤ D (T + 1) * ∑ t ∈ Finset.Icc 1 T, Γ t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (hc_le _ hT1) (hΓ t ht)
  have h3 : c (T + 1) * r0 / T ≤ (D (T + 1) / T) * r0 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hc_le _ hT1) hr0) hT_pos.le
  linarith [mul_le_mul_of_nonneg_left hsum1 (div_nonneg hη.le hT_pos.le),
    mul_le_mul_of_nonneg_left hsum2 (div_nonneg hη.le hT_pos.le),
    show (η / T) * (D (T + 1) * ∑ t ∈ Finset.Icc 1 T, Γ t) +
      (η / T) * (D (T + 1) * ∑ t ∈ Finset.Icc 1 T, Γ t) =
      (2 * η * D (T + 1) / T) * ∑ t ∈ Finset.Icc 1 T, Γ t by ring]

/-! ### 2. Expected average regret bound -/

private lemma integrable_and_integral_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ℕ) {f : ℕ → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    have ha := hf a (Finset.mem_cons_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    simp_rw [Finset.sum_cons]; exact ⟨ha.add hs_int, by rw [integral_add ha hs_int, hs_eq]⟩

/-- Expected average regret bound for stochastic additive gradient transformations when
`𝔼[g_t | ℱ_t] ∈ ∂_X f_t(x_t)` a.s. and `𝔼[‖Δ_t‖] ≤ D_t` for non-decreasing `D`. -/
theorem gradTransform_expected_regret_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Set E} {f : ℕ → E → ℝ} {η : ℝ} (hη : 0 < η) {T : ℕ} (hT : 1 ≤ T)
    {x g u Δ : ℕ → Ω → E} {D Γ : ℕ → ℝ} {x₁ xStar : E} (hxStar : xStar ∈ X) (hx₁ : ∀ ω, x 1 ω = x₁)
    (htraj : ∀ᵐ ω ∂μ, IsGradTransformTraj η T (fun s ↦ x s ω) (fun s ↦ g s ω)
      (fun s ↦ u s ω) (fun s ↦ Δ s ω))
    (hx_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (x t))
    (hg_int : ∀ t ∈ Finset.Icc 1 T, Integrable (g t) μ)
    (hgbar : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ,
      (μ[g t | ℱ t]) ω ∈ Optimization.subdiffOn X (f t) (x t ω))
    (hu : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ Γ t)
    (hD_mono : MonotoneOn D (Set.Icc 1 (T + 1)))
    (hΔ_int : ∀ t ∈ Finset.Icc 1 (T + 1), Integrable (fun ω ↦ ‖Δ t ω‖) μ)
    (hΔ_le : ∀ t ∈ Finset.Icc 1 (T + 1), ∫ ω, ‖Δ t ω‖ ∂μ ≤ D t)
    (hreg_int : Integrable (fun ω ↦ avgRegret f (fun s ↦ x s ω) xStar T) μ) :
    ∫ ω, avgRegret f (fun s ↦ x s ω) xStar T ∂μ ≤
      (2 * η * D (T + 1) / T) * (∑ t ∈ Finset.Icc 1 T, Γ t) +
        (η / (2 * T)) * (∑ t ∈ Finset.Icc 1 T, Γ t ^ 2) +
        ‖x₁ - xStar‖ ^ 2 / (2 * η * T) + (D (T + 1) / T) * ‖x₁ - xStar‖ := by
  have hΓ_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ Γ t := fun t ht ↦ by
    obtain ⟨ω, hω⟩ := (hu t ht).exists; exact (norm_nonneg _).trans hω
  have hu_all := ae_ball_iff (Finset.countable_toSet _) |>.mpr hu
  let ξ : ℕ → Ω → E := fun t ω ↦ g t ω - (μ[g t | ℱ t]) ω
  have hξ_int : ∀ t ∈ Finset.Icc 1 T, Integrable (ξ t) μ := fun t ht ↦
    (hg_int t ht).sub integrable_condExp
  have hx_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ,
      ‖x t ω - xStar‖ ≤ ‖x₁ - xStar‖ + η * ∑ i ∈ Finset.Ico 1 t, Γ i := fun t ht ↦ by
    obtain ⟨ht_lo, ht_hi⟩ := Finset.mem_Icc.mp ht
    filter_upwards [htraj, hu_all] with ω htr huω
    rw [gradTransform_iterate_eq_sub_sum htr ht_lo (by omega), hx₁ ω,
      show x₁ - η • ∑ i ∈ Finset.Ico 1 t, u i ω - xStar =
        (x₁ - xStar) - η • ∑ i ∈ Finset.Ico 1 t, u i ω by abel]
    refine (norm_sub_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg hη.le]
    refine add_le_add_right (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hη.le) _
    exact Finset.sum_le_sum fun i hi ↦ huω i (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Ico.mp hi).1, by have := (Finset.mem_Ico.mp hi).2; omega⟩)
  have hinner_int : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ⟪ξ t ω, x t ω - xStar⟫_ℝ) μ :=
    fun t ht ↦ (innerSL ℝ).integrable_of_bilin_of_bdd_right _ (hξ_int t ht)
      (((hx_meas t ht).sub stronglyMeasurable_const).mono (ℱ.le t)).aestronglyMeasurable
      (hx_bdd t ht)
  have hinner_zero : ∀ t ∈ Finset.Icc 1 T, ∫ ω, ⟪ξ t ω, x t ω - xStar⟫_ℝ ∂μ = 0 := fun t ht ↦ by
    have hsm : StronglyMeasurable[ℱ t] (fun ω ↦ x t ω - xStar) :=
      (hx_meas t ht).sub stronglyMeasurable_const
    have hpull := condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) hsm
      (hinner_int t ht) (hξ_int t ht)
    have hsub : μ[ξ t | ℱ t] =ᵐ[μ] μ[g t | ℱ t] - μ[μ[g t | ℱ t] | ℱ t] :=
      condExp_sub (hg_int t ht) integrable_condExp (ℱ t)
    have hidem : μ[μ[g t | ℱ t] | ℱ t] = μ[g t | ℱ t] :=
      condExp_of_stronglyMeasurable (ℱ.le t) stronglyMeasurable_condExp integrable_condExp
    have hzero_ae : μ[fun ω ↦ ⟪ξ t ω, x t ω - xStar⟫_ℝ | ℱ t] =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hpull, hsub] with ω hp hω
      change (μ[fun ω' ↦ (innerSL ℝ) (ξ t ω') (x t ω' - xStar) | ℱ t]) ω = 0
      rw [hp, hω, Pi.sub_apply, hidem, sub_self, map_zero, zero_apply]
    rw [← integral_condExp (ℱ.le t), integral_congr_ae hzero_ae, integral_zero]
  have hs1 := integrable_and_integral_sum (Finset.Icc 1 T) (μ := μ) fun t ht ↦
    (hΔ_int (t + 1) (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega,
      by have := (Finset.mem_Icc.mp ht).2; omega⟩)).mul_const (Γ t)
  have hT1 : T + 1 ∈ Finset.Icc 1 (T + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hs2 := integrable_and_integral_sum (Finset.Icc 1 T) (μ := μ) fun t _ ↦
    (hΔ_int (T + 1) hT1).mul_const (Γ t)
  have hs6 := integrable_and_integral_sum (Finset.Icc 1 T) hinner_int
  let g1 : Ω → ℝ := fun ω ↦ (η / T) * (∑ t ∈ Finset.Icc 1 T, ‖Δ (t + 1) ω‖ * Γ t) +
    (η / T) * ∑ t ∈ Finset.Icc 1 T, ‖Δ (T + 1) ω‖ * Γ t
  let g2 : Ω → ℝ := fun ω ↦ ‖Δ (T + 1) ω‖ * ‖x₁ - xStar‖ / T +
    (‖x₁ - xStar‖ ^ 2 / (2 * η * T) + (η / (2 * T)) * ∑ t ∈ Finset.Icc 1 T, Γ t ^ 2)
  let g3 : Ω → ℝ := fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ⟪ξ t ω, x t ω - xStar⟫_ℝ
  have hg1 : Integrable g1 μ := (hs1.1.const_mul (η / T)).add (hs2.1.const_mul (η / T))
  have hg2 : Integrable g2 μ :=
    (((hΔ_int (T + 1) hT1).mul_const ‖x₁ - xStar‖).div_const (T : ℝ)).add (integrable_const _)
  have hg3 : Integrable g3 μ := hs6.1.const_mul (T : ℝ)⁻¹
  have hae_le : (fun ω ↦ avgRegret f (fun s ↦ x s ω) xStar T) ≤ᵐ[μ] (g1 + g2) - g3 := by
    filter_upwards [htraj, ae_ball_iff (Finset.countable_toSet _) |>.mpr hgbar, hu_all] with
      ω htr hgb huω
    have hsp := gradTransform_avgRegret_le_spade hη hT hxStar htr hgb huω
    rw [hx₁ ω] at hsp; simpa only [Pi.sub_apply, Pi.add_apply, g1, g2, g3, ξ] using
      hsp.trans_eq (by ring)
  have hint_le := integral_mono_ae hreg_int ((hg1.add hg2).sub hg3) hae_le
  have hrhs_eval : ∫ ω, ((g1 + g2) - g3) ω ∂μ =
      (η / T) * (∑ t ∈ Finset.Icc 1 T, (∫ ω, ‖Δ (t + 1) ω‖ ∂μ) * Γ t) +
        (η / T) * (∑ t ∈ Finset.Icc 1 T, (∫ ω, ‖Δ (T + 1) ω‖ ∂μ) * Γ t) +
        (∫ ω, ‖Δ (T + 1) ω‖ ∂μ) * ‖x₁ - xStar‖ / T + ‖x₁ - xStar‖ ^ 2 / (2 * η * T) +
        (η / (2 * T)) * (∑ t ∈ Finset.Icc 1 T, Γ t ^ 2) := by
    change ∫ ω, ((g1 + g2) ω - g3 ω) ∂μ = _
    rw [integral_sub (hg1.add hg2) hg3]
    change (∫ ω, (g1 ω + g2 ω) ∂μ) - _ = _
    rw [integral_add hg1 hg2]; dsimp only [g1, g2, g3]
    rw [integral_add (hs1.1.const_mul _) (hs2.1.const_mul _),
      integral_add (((hΔ_int (T + 1) hT1).mul_const _).div_const _) (integrable_const _),
      integral_const_mul, hs1.2, integral_const_mul, hs2.2, integral_div, integral_mul_const,
      integral_const, probReal_univ, one_smul, integral_const_mul, hs6.2]
    simp only [integral_mul_const]; rw [Finset.sum_eq_zero fun t ht ↦ hinner_zero t ht]; ring
  linarith [spade_bound_of_carry_le hη hT hD_mono hΔ_le hΓ_nn (norm_nonneg (x₁ - xStar))]

/-! ### 3. Predictable inner-product MGF and Hoeffding concentration -/

private lemma aemeasurable_of_isCondSubgaussianVec {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {d : ℕ} {ξ : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hξ : IsCondSubgaussianVec m μ ξ σ) : AEStronglyMeasurable ξ μ := by
  have hcoord : ∀ i : Fin d, AEMeasurable (fun ω ↦ ξ ω i) μ := fun i ↦ by
    have hint := (isCondSubgaussianVec_iff.mp hξ).1 (EuclideanSpace.single i 1)
    simpa [Function.comp_def, EuclideanSpace.inner_single_right, Real.log_exp] using
      Real.measurable_log.comp_aemeasurable hint.1.aemeasurable
  exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp_aemeasurable
    (aemeasurable_pi_iff.mpr hcoord)).aestronglyMeasurable

private lemma integrable_exp_mul_norm_of_isCondSubgaussianVec {Ω : Type*}
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {d : ℕ}
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hξ : IsCondSubgaussianVec m μ ξ σ) {C : ℝ} (hC : 0 ≤ C) :
    Integrable (fun ω ↦ Real.exp (C * ‖ξ ω‖)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (C * ‖ξ ω‖)) μ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).comp_aestronglyMeasurable
      (aemeasurable_of_isCondSubgaussianVec hξ)
  have hsum_int : Integrable (fun ω ↦ ∑ s : Fin d → Bool,
      Real.exp ⟪ξ ω, WithLp.toLp 2 fun i ↦ if s i then C else -C⟫_ℝ) μ := by
    convert integrable_finsetSum' (Finset.univ : Finset (Fin d → Bool))
      (fun s _ ↦ (isCondSubgaussianVec_iff.mp hξ).1
        (WithLp.toLp 2 fun i ↦ if s i then C else -C)) using 1
    ext ω; simp [Finset.sum_apply]
  refine hsum_int.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  let s₀ : Fin d → Bool := fun i ↦ decide (0 ≤ ξ ω i)
  have hl1 : ‖ξ ω‖ ≤ ∑ i : Fin d, |ξ ω i| := by
    refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i : Fin d ↦ |ξ ω i|) fun _ _ ↦ abs_nonneg _
  have hinner : ⟪ξ ω, WithLp.toLp 2 fun i ↦ if s₀ i then C else -C⟫_ℝ =
      C * ∑ i : Fin d, |ξ ω i| := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [s₀]; split_ifs with h
    · rw [decide_eq_true_eq] at h; rw [abs_of_nonneg h]
    · rw [decide_eq_true_eq, not_le] at h; rw [abs_of_neg h]; ring
  exact (Real.exp_le_exp.mpr (hinner ▸ mul_le_mul_of_nonneg_left hl1 hC)).trans
    (Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ s₀))

private lemma integrable_exp_inner_predictable {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {d : ℕ} {ξ V : Ω → EuclideanSpace ℝ (Fin d)} {σ K : ℝ}
    (hm : m ≤ mΩ) (hξ : IsCondSubgaussianVec m μ ξ σ)
    (hV_meas : StronglyMeasurable[m] V) (hK : 0 ≤ K) (hV_bdd : ∀ᵐ ω ∂μ, ‖V ω‖ ≤ K) :
    Integrable (fun ω ↦ Real.exp ⟪ξ ω, V ω⟫_ℝ) μ := by
  have hpair :=
    (aemeasurable_of_isCondSubgaussianVec hξ).prodMk (hV_meas.mono hm).aestronglyMeasurable
  refine (integrable_exp_mul_norm_of_isCondSubgaussianVec hξ hK).mono'
    (Real.continuous_exp.comp_aestronglyMeasurable
      ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable hpair)) ?_
  filter_upwards [hV_bdd] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, mul_comm]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hω (norm_nonneg _))

/-- Conditional MGF bound for `⟪ξ, V⟫` when `ξ` is conditionally sub-Gaussian and `V` is bounded
and `m`-strongly measurable (`‖V‖ ≤ K` a.s.). -/
theorem isCondSubgaussianVec_condExp_inner_mgf_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ) {d : ℕ}
    {ξ V : Ω → EuclideanSpace ℝ (Fin d)} {σ K : ℝ}
    (hξ : IsCondSubgaussianVec m μ ξ σ) (hV_meas : StronglyMeasurable[m] V)
    (hK : 0 ≤ K) (hV_bdd : ∀ᵐ ω ∂μ, ‖V ω‖ ≤ K) :
    μ[fun ω ↦ Real.exp ⟪ξ ω, V ω⟫_ℝ | m] ≤ᵐ[μ] fun _ ↦ Real.exp (σ ^ 2 * K ^ 2 / 2) := by
  have : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  let Vn : ℕ → @SimpleFunc Ω m (EuclideanSpace ℝ (Fin d)) := hV_meas.approxBounded K
  have hVn_bdd : ∀ n ω, ‖Vn n ω‖ ≤ K := hV_meas.norm_approxBounded_le hK
  have hVn_int : ∀ n, Integrable (fun ω ↦ Real.exp ⟪ξ ω, Vn n ω⟫_ℝ) μ := fun n ↦
    integrable_exp_inner_predictable hm hξ (Vn n).stronglyMeasurable hK
      (Filter.Eventually.of_forall (hVn_bdd n))
  have hsimple_step : ∀ (W : @SimpleFunc Ω m (EuclideanSpace ℝ (Fin d))), (∀ ω, ‖W ω‖ ≤ K) →
      ∀ s : Set Ω, MeasurableSet[m] s →
        ∫ ω in s, Real.exp ⟪ξ ω, W ω⟫_ℝ ∂μ ≤ ∫ _ in s, Real.exp (σ ^ 2 * K ^ 2 / 2) ∂μ := by
    intro W hW s hs
    let R_W := @SimpleFunc.range Ω (EuclideanSpace ℝ (Fin d)) m W
    let A : EuclideanSpace ℝ (Fin d) → Set Ω := fun v ↦ s ∩ W ⁻¹' {v}
    have hA_m : ∀ v ∈ R_W, MeasurableSet[m] (A v) := fun v _ ↦
      hs.inter (@SimpleFunc.measurableSet_fiber Ω (EuclideanSpace ℝ (Fin d)) m W v)
    have hA_meas : ∀ v ∈ R_W, MeasurableSet (A v) := fun v hv ↦ hm _ (hA_m v hv)
    have hA_disj :
        Set.Pairwise (R_W : Set (EuclideanSpace ℝ (Fin d))) (Function.onFun Disjoint A) :=
      fun u _ v _ huv ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
        huv ((Set.mem_singleton_iff.mp h1.2).symm.trans (Set.mem_singleton_iff.mp h2.2))
    have hs_eq : (⋃ v ∈ R_W, A v) = s := by
      ext ω
      simp only [Set.mem_iUnion, A, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h1, _⟩ ↦ h1, fun hω ↦ ⟨W ω,
        @SimpleFunc.mem_range_self Ω (EuclideanSpace ℝ (Fin d)) m W ω, hω, rfl⟩⟩
    have hW_int := integrable_exp_inner_predictable hm hξ W.stronglyMeasurable hK
      (Filter.Eventually.of_forall hW)
    rw [← hs_eq, integral_biUnion_finset R_W hA_meas hA_disj (fun _ _ ↦ hW_int.integrableOn),
      integral_biUnion_finset R_W hA_meas hA_disj
        (fun _ _ ↦ integrableOn_const (measure_ne_top _ _))]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    by_cases hne : (A v).Nonempty
    · obtain ⟨ω₀, _, hWω₀⟩ := hne
      have hv_norm : ‖v‖ ≤ K := by
        simpa [Set.mem_preimage, Set.mem_singleton_iff.mp hWω₀] using hW ω₀
      rw [setIntegral_congr_fun (hA_meas v hv) (fun ω hω ↦ by rw [Set.mem_singleton_iff.mp hω.2]),
        ← setIntegral_condExp hm ((isCondSubgaussianVec_iff.mp hξ).1 v) (hA_m v hv)]
      refine setIntegral_mono_ae_restrict integrable_condExp.integrableOn
        (integrableOn_const (measure_ne_top _ _)) (ae_restrict_of_ae ?_)
      filter_upwards [(isCondSubgaussianVec_iff.mp hξ).2 v] with ω hω
      exact hω.trans (Real.exp_le_exp.mpr (by gcongr))
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
  refine ae_of_ae_trim hm (ae_le_of_forall_setIntegral_le
    (integrable_condExp.trim hm stronglyMeasurable_condExp)
    ((integrable_const _).trim hm stronglyMeasurable_const) fun s hs _ ↦ ?_)
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hs,
    ← setIntegral_trim hm stronglyMeasurable_const hs,
    setIntegral_condExp hm (integrable_exp_inner_predictable hm hξ hV_meas hK hV_bdd) hs]
  refine le_of_tendsto' (tendsto_integral_of_dominated_convergence (fun ω ↦ Real.exp (K * ‖ξ ω‖))
    (fun n ↦ (hVn_int n).aestronglyMeasurable.restrict)
    (integrable_exp_mul_norm_of_isCondSubgaussianVec hξ hK).integrableOn
    (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_) (ae_restrict_of_ae ?_))
    fun n ↦ hsimple_step (Vn n) (hVn_bdd n) s hs
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, mul_comm]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hVn_bdd n ω) (norm_nonneg _))
  · filter_upwards [hV_meas.tendsto_approxBounded_ae hV_bdd] with ω hω
    exact (Real.continuous_exp.tendsto _).comp
      (((innerSL ℝ (ξ ω)).continuous.tendsto (V ω)).comp hω)

/-- Martingale MGF bound showing `z_T = (1 / T) ∑_{t=1}^T ⟪ξ_t, x_t - x_*⟫` has sub-Gaussian MGF
with variance proxy `σ^2 * R^2 / T`. -/
theorem hasSubgaussianMGF_avg_inner_noise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {T : ℕ} (hT : 1 ≤ T) {g x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {σ R : ℝ} (hR : 0 ≤ R)
    (hx_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (x t))
    (hg_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hx_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖x t ω - xStar‖ ≤ R)
    (hξ_subG : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussianVec (ℱ t) μ (fun ω ↦ g t ω - (μ[g t | ℱ t]) ω) σ) :
    HasSubgaussianMGF
      (fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
        ⟪g t ω - (μ[g t | ℱ t]) ω, x t ω - xStar⟫_ℝ)
      (.mk (σ ^ 2 * R ^ 2 / T) (by positivity)) μ := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  let ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ g t ω - (μ[g t | ℱ t]) ω
  let Y : ℕ → Ω → ℝ := fun t ω ↦ ⟪ξ t ω, x t ω - xStar⟫_ℝ
  let S : ℕ → Ω → ℝ := fun m ω ↦ ∑ t ∈ Finset.Icc 1 m, Y t ω
  have hS_meas : ∀ m, m ≤ T → StronglyMeasurable[ℱ (m + 1)] (S m) := by
    intro m hmT; induction m with
    | zero => rw [show S 0 = 0 by ext; simp [S]]; exact stronglyMeasurable_zero
    | succ k ih =>
      have hk1 : k + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, hmT⟩
      have hcond_sm : StronglyMeasurable[ℱ (k + 1)] (μ[g (k + 1) | ℱ (k + 1)]) :=
        stronglyMeasurable_condExp
      have hξ_m : StronglyMeasurable[ℱ (k + 1 + 1)] (ξ (k + 1)) :=
        (hg_meas (k + 1) hk1).sub (hcond_sm.mono (ℱ.mono (by omega)))
      have hx_m : StronglyMeasurable[ℱ (k + 1 + 1)] (fun ω ↦ x (k + 1) ω - xStar) :=
        ((hx_meas (k + 1) hk1).sub stronglyMeasurable_const).mono (ℱ.mono (by omega))
      have hY_m : StronglyMeasurable[ℱ (k + 1 + 1)] (Y (k + 1)) :=
        Continuous.comp_stronglyMeasurable (g := fun p : EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) ↦ ⟪p.1, p.2⟫_ℝ) (by fun_prop) (hξ_m.prodMk hx_m)
      rw [show S (k + 1) = fun ω ↦ Y (k + 1) ω + S k ω by
        ext; simp [S, show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]]
      exact hY_m.add ((ih (by omega)).mono (ℱ.mono (by omega)))
  have hY_step : ∀ t ∈ Finset.Icc 1 T, ∀ a : ℝ,
      Integrable (fun ω ↦ Real.exp (a * Y t ω)) μ ∧
        μ[fun ω ↦ Real.exp (a * Y t ω) | ℱ t] ≤ᵐ[μ]
          fun _ ↦ Real.exp (a ^ 2 * σ ^ 2 * R ^ 2 / 2) := fun t ht a ↦ by
    let V : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ a • (x t ω - xStar)
    have hV_sm : StronglyMeasurable[ℱ t] V :=
      ((hx_meas t ht).sub stronglyMeasurable_const).const_smul a
    have hV_bdd : ∀ᵐ ω ∂μ, ‖V ω‖ ≤ |a| * R := by
      filter_upwards [hx_bdd t ht] with ω hω
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg a)
    have hK_nn : 0 ≤ |a| * R := mul_nonneg (abs_nonneg a) hR
    rw [show (fun ω ↦ Real.exp (a * Y t ω)) = fun ω ↦ Real.exp ⟪ξ t ω, V ω⟫_ℝ by
      ext; simp [Y, V, real_inner_smul_right]]
    refine ⟨integrable_exp_inner_predictable (ℱ.le t) (hξ_subG t ht) hV_sm hK_nn hV_bdd, ?_⟩
    filter_upwards [isCondSubgaussianVec_condExp_inner_mgf_le (ℱ.le t) (hξ_subG t ht)
      hV_sm hK_nn hV_bdd] with ω hω
    exact hω.trans_eq (by congr 1; rw [mul_pow, sq_abs]; ring)
  have hind : ∀ m, m ≤ T → ∀ a : ℝ, Integrable (fun ω ↦ Real.exp (a * S m ω)) μ ∧
      ∫ ω, Real.exp (a * S m ω) ∂μ ≤ Real.exp ((m : ℝ) * a ^ 2 * σ ^ 2 * R ^ 2 / 2) := by
    intro m hmT; induction m with
    | zero => intro a; simp [S]
    | succ k ih =>
      intro a; have hkT : k ≤ T := by omega
      have hk1 : k + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, hmT⟩
      have hsplit : ∀ ω, Real.exp (a * S (k + 1) ω) =
          Real.exp (a * S k ω) * Real.exp (a * Y (k + 1) ω) := fun ω ↦ by
        dsimp [S]; rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), mul_add, Real.exp_add, mul_comm]
      have hint_prod : Integrable (fun ω ↦ Real.exp (a * S (k + 1) ω)) μ := by
        refine (((ih hkT (2 * a)).1.add (hY_step (k + 1) hk1 (2 * a)).1).div_const 2).mono' ?_
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        · simp_rw [hsplit]
          exact (ih hkT a).1.aestronglyMeasurable.mul (hY_step (k + 1) hk1 a).1.aestronglyMeasurable
        · rw [Real.norm_of_nonneg (Real.exp_pos _).le, hsplit, Pi.add_apply,
            show 2 * a * S k ω = a * S k ω + a * S k ω by ring,
            show 2 * a * Y (k + 1) ω = a * Y (k + 1) ω + a * Y (k + 1) ω by ring,
            Real.exp_add, Real.exp_add]
          nlinarith [sq_nonneg (Real.exp (a * S k ω) - Real.exp (a * Y (k + 1) ω))]
      refine ⟨hint_prod, ?_⟩
      have hf_sm : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ Real.exp (a * S k ω)) :=
        Real.continuous_exp.comp_stronglyMeasurable ((hS_meas k hkT).const_mul a)
      have hint_mul : Integrable ((fun ω ↦ Real.exp (a * S k ω)) *
          (fun ω ↦ Real.exp (a * Y (k + 1) ω))) μ := by
        convert hint_prod using 1; ext ω; exact (hsplit ω).symm
      have hpull := condExp_mul_of_stronglyMeasurable_left hf_sm hint_mul (hY_step (k + 1) hk1 a).1
      have hcond_le : μ[fun ω ↦ Real.exp (a * S (k + 1) ω) | ℱ (k + 1)] ≤ᵐ[μ]
          fun ω ↦ Real.exp (a * S k ω) * Real.exp (a ^ 2 * σ ^ 2 * R ^ 2 / 2) := by
        filter_upwards [hpull, (hY_step (k + 1) hk1 a).2] with ω hp hy
        have hp' : (μ[fun ω' ↦ Real.exp (a * S (k + 1) ω') | ℱ (k + 1)]) ω =
            Real.exp (a * S k ω) * (μ[fun ω' ↦ Real.exp (a * Y (k + 1) ω') | ℱ (k + 1)]) ω := by
          convert hp using 2; ext ω'; exact hsplit ω'
        exact hp' ▸ mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le
      rw [← integral_condExp (ℱ.le (k + 1))]
      refine (integral_mono_ae integrable_condExp ((ih hkT a).1.mul_const _) hcond_le).trans ?_
      rw [integral_mul_const]
      refine (mul_le_mul_of_nonneg_right (ih hkT a).2 (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]; congr 1; push_cast; ring
  have hfun : ∀ lam : ℝ, (fun ω ↦ Real.exp (lam * ((T : ℝ)⁻¹ * S T ω))) =
      fun ω ↦ Real.exp ((lam * (T : ℝ)⁻¹) * S T ω) := fun _ ↦ by ext; ring_nf
  refine { integrable_exp_mul := fun lam ↦ by rw [hfun lam]; exact (hind T le_rfl _).1
           mgf_le := fun lam ↦ ?_ }
  rw [mgf, hfun lam]; refine (hind T le_rfl (lam * (T : ℝ)⁻¹)).2.trans_eq ?_
  congr 1; simp only [NNReal.coe_mk]; field_simp [hT_pos.ne']

private lemma subG_tail_exp_eq {T : ℕ} (hT : 1 ≤ T) (σ R ε : ℝ) :
    -ε ^ 2 / (2 * ((.mk (σ ^ 2 * R ^ 2 / T) (by positivity) : ℝ≥0) : ℝ)) =
      -ε ^ 2 * T / (2 * R ^ 2 * σ ^ 2) := by
  simp only [NNReal.coe_mk]; have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  by_cases hR0 : R = 0; · simp [hR0]
  by_cases hσ0 : σ = 0; · simp [hσ0]
  field_simp [hT_ne, hR0, hσ0]

/-- One-sided lower-tail Hoeffding bound for the normalized inner-product noise sum `z_T`. -/
theorem measureReal_avg_inner_noise_neg_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {T : ℕ} (hT : 1 ≤ T) {g x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {σ R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hx_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (x t))
    (hg_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hx_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖x t ω - xStar‖ ≤ R)
    (hξ_subG : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussianVec (ℱ t) μ (fun ω ↦ g t ω - (μ[g t | ℱ t]) ω) σ) :
    μ.real {ω | ε ≤ -((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
        ⟪g t ω - (μ[g t | ℱ t]) ω, x t ω - xStar⟫_ℝ)} ≤
      Real.exp (-ε ^ 2 * T / (2 * R ^ 2 * σ ^ 2)) := by
  exact ((hasSubgaussianMGF_avg_inner_noise hT hR hx_meas hg_meas hx_bdd hξ_subG).neg.measure_ge_le
    hε).trans_eq (congrArg Real.exp (subG_tail_exp_eq hT σ R ε))

/-- Two-sided Hoeffding tail bound `ℙ(|z_T| ≥ ε) ≤ 2 exp(-ε^2 T / (2 R^2 σ^2))` for `z_T`. -/
theorem measureReal_abs_avg_inner_noise_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {T : ℕ} (hT : 1 ≤ T) {g x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {σ R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hx_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (x t))
    (hg_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hx_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖x t ω - xStar‖ ≤ R)
    (hξ_subG : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussianVec (ℱ t) μ (fun ω ↦ g t ω - (μ[g t | ℱ t]) ω) σ) :
    μ.real {ω | ε ≤ |(T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
        ⟪g t ω - (μ[g t | ℱ t]) ω, x t ω - xStar⟫_ℝ|} ≤
      2 * Real.exp (-ε ^ 2 * T / (2 * R ^ 2 * σ ^ 2)) := by
  let z : Ω → ℝ := fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
    ⟪g t ω - (μ[g t | ℱ t]) ω, x t ω - xStar⟫_ℝ
  have hpos : μ.real {ω | ε ≤ z ω} ≤ Real.exp (-ε ^ 2 * T / (2 * R ^ 2 * σ ^ 2)) :=
    ((hasSubgaussianMGF_avg_inner_noise hT hR hx_meas hg_meas hx_bdd hξ_subG).measure_ge_le
      hε).trans_eq (congrArg Real.exp (subG_tail_exp_eq hT σ R ε))
  have hneg := measureReal_avg_inner_noise_neg_ge_le hT hR hε hx_meas hg_meas hx_bdd hξ_subG
  have hsub : {ω | ε ≤ |z ω|} ⊆ {ω | ε ≤ z ω} ∪ {ω | ε ≤ -z ω} := fun ω hω ↦ by
    change ε ≤ |z ω| at hω; exact le_abs.mp hω
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-! ### 4. High-probability average regret bounds -/

/-- Sharp `√(log(2/δ))` high-probability average regret bound (`0 < δ ≤ 2`) when `‖Δ_t‖ ≤ D_t`
holds for `1 ≤ t ≤ T + 1` with probability at least `1 - δ`. -/
theorem gradTransform_highProb_regret_le_sqrt_log {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {η : ℝ} (hη : 0 < η) {T : ℕ} (hT : 1 ≤ T)
    {x g u Δ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {D Γ : ℕ → ℝ}
    {x₁ xStar : EuclideanSpace ℝ (Fin d)} {σ R δ : ℝ}
    (hxStar : xStar ∈ X) (hσ : 0 ≤ σ) (hR : 0 ≤ R) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hx₁ : ∀ ω, x 1 ω = x₁)
    (htraj : ∀ᵐ ω ∂μ, IsGradTransformTraj η T (fun s ↦ x s ω) (fun s ↦ g s ω)
      (fun s ↦ u s ω) (fun s ↦ Δ s ω))
    (hx_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (x t))
    (hg_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hgbar : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ,
      (μ[g t | ℱ t]) ω ∈ Optimization.subdiffOn X (f t) (x t ω))
    (hu : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ Γ t)
    (hx_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖x t ω - xStar‖ ≤ R)
    (hξ_subG : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussianVec (ℱ t) μ (fun ω ↦ g t ω - (μ[g t | ℱ t]) ω) σ)
    (hD_mono : MonotoneOn D (Set.Icc 1 (T + 1)))
    (hΔ_prob : 1 - δ ≤ μ.real {ω | ∀ t ∈ Finset.Icc 1 (T + 1), ‖Δ t ω‖ ≤ D t}) :
    1 - 2 * δ ≤ μ.real {ω | avgRegret f (fun s ↦ x s ω) xStar T ≤
      (2 * η * D (T + 1) / T) * (∑ t ∈ Finset.Icc 1 T, Γ t) +
        (η / (2 * T)) * (∑ t ∈ Finset.Icc 1 T, Γ t ^ 2) +
        ‖x₁ - xStar‖ ^ 2 / (2 * η * T) + (D (T + 1) / T) * ‖x₁ - xStar‖ +
        (Real.sqrt 2 * R * σ / Real.sqrt T) * Real.sqrt (Real.log (2 / δ))} := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΓ_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ Γ t := fun t ht ↦ by
    obtain ⟨ω, hω⟩ := (hu t ht).exists; exact (norm_nonneg _).trans hω
  let z : Ω → ℝ := fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
    ⟪g t ω - (μ[g t | ℱ t]) ω, x t ω - xStar⟫_ℝ
  let eps : ℝ := (Real.sqrt 2 * R * σ / Real.sqrt T) * Real.sqrt (Real.log (2 / δ))
  let E_Δ : Set Ω := {ω | ∀ t ∈ Finset.Icc 1 (T + 1), ‖Δ t ω‖ ≤ D t}
  let B_z : Set Ω := {ω | eps < -z ω}
  let P_good : Ω → Prop := fun ω ↦
    IsGradTransformTraj η T (fun s ↦ x s ω) (fun s ↦ g s ω) (fun s ↦ u s ω) (fun s ↦ Δ s ω) ∧
      (∀ t ∈ Finset.Icc 1 T, (μ[g t | ℱ t]) ω ∈ Optimization.subdiffOn X (f t) (x t ω)) ∧
      (∀ t ∈ Finset.Icc 1 T, ‖u t ω‖ ≤ Γ t)
  let N : Set Ω := {ω | ¬P_good ω}
  let G : Set Ω := {ω | avgRegret f (fun s ↦ x s ω) xStar T ≤
    (2 * η * D (T + 1) / T) * (∑ t ∈ Finset.Icc 1 T, Γ t) +
      (η / (2 * T)) * (∑ t ∈ Finset.Icc 1 T, Γ t ^ 2) +
      ‖x₁ - xStar‖ ^ 2 / (2 * η * T) + (D (T + 1) / T) * ‖x₁ - xStar‖ + eps}
  have hN_real : μ.real N = 0 := by
    have hae : ∀ᵐ ω ∂μ, P_good ω := by
      filter_upwards [htraj, ae_ball_iff (Finset.countable_toSet _) |>.mpr hgbar,
        ae_ball_iff (Finset.countable_toSet _) |>.mpr hu] with ω h1 h2 h3 using ⟨h1, h2, h3⟩
    have hN0 : μ N = 0 := ae_iff.mp hae; simp [Measure.real, hN0]
  have hBz_le : μ.real B_z ≤ δ := by
    by_cases hRσ : R * σ = 0
    · have heps0 : eps = 0 := by rcases mul_eq_zero.mp hRσ with rfl | rfl <;> simp [eps]
      have hsubG0 : HasSubgaussianMGF z 0 μ := by
        convert hasSubgaussianMGF_avg_inner_noise hT hR hx_meas hg_meas hx_bdd hξ_subG
        ext; rcases mul_eq_zero.mp hRσ with rfl | rfl <;> simp
      have hz0 := hsubG0.ae_eq_zero_of_hasSubgaussianMGF_zero
      rw [Filter.EventuallyEq, ae_iff] at hz0
      have hnull : μ B_z = 0 := measure_mono_null (fun ω hω ↦ by
        simp only [B_z, heps0, Set.mem_ofPred_eq] at hω
        simp only [Pi.zero_apply, Set.mem_ofPred_eq]; linarith) hz0
      have : μ.real B_z = 0 := by simp [Measure.real, hnull]
      linarith
    have htail := measureReal_avg_inner_noise_neg_ge_le hT hR (by positivity : 0 ≤ eps)
      hx_meas hg_meas hx_bdd hξ_subG
    have heps_sq : -eps ^ 2 * T / (2 * R ^ 2 * σ ^ 2) = -Real.log (2 / δ) := by
      dsimp [eps]
      rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hT_pos.le,
        Real.sq_sqrt (Real.log_nonneg ((one_le_div hδ0).mpr hδ2))]
      field_simp [hT_pos.ne', left_ne_zero_of_mul hRσ, right_ne_zero_of_mul hRσ]
    have hsub_ge : B_z ⊆ {ω | eps ≤ -z ω} := fun _ hω ↦ le_of_lt (by simpa [B_z] using hω)
    refine (measureReal_mono hsub_ge).trans ((htail.trans_eq ?_).trans (by linarith : δ / 2 ≤ δ))
    rw [heps_sq, Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ0), inv_div]
  have hcover : E_Δ ⊆ G ∪ (B_z ∪ N) := fun ω hω ↦ by
    by_cases hmem : ω ∈ B_z ∪ N; · exact Or.inr hmem
    rw [Set.mem_union, not_or] at hmem; obtain ⟨hBzω, hNω⟩ := hmem
    simp only [N, Set.mem_ofPred_eq, not_not] at hNω; obtain ⟨htr, hgb, huω⟩ := hNω
    have hsp := gradTransform_avgRegret_le_spade hη hT hxStar htr hgb huω; rw [hx₁ ω] at hsp
    have hcarry := spade_bound_of_carry_le hη hT hD_mono hω hΓ_nn (norm_nonneg (x₁ - xStar))
    have hnoise : -z ω ≤ eps := not_lt.mp hBzω
    exact Or.inl (by simp only [G, Set.mem_ofPred_eq]; dsimp [z] at hnoise; linarith)
  have hmeas_E : μ.real E_Δ ≤ μ.real G + μ.real (B_z ∪ N) :=
    (measureReal_mono hcover).trans (measureReal_union_le _ _)
  have hmeas_BN : μ.real (B_z ∪ N) ≤ μ.real B_z + μ.real N := measureReal_union_le _ _
  change 1 - 2 * δ ≤ μ.real G; linarith

/-- High-probability average regret bound with additive `(√2 R σ / √T) log(2/δ)` slack for all
`0 < δ` when `‖Δ_t‖ ≤ D_t` holds for `1 ≤ t ≤ T + 1` with probability at least `1 - δ`. -/
theorem gradTransform_highProb_regret_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {η : ℝ} (hη : 0 < η) {T : ℕ} (hT : 1 ≤ T)
    {x g u Δ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {D Γ : ℕ → ℝ}
    {x₁ xStar : EuclideanSpace ℝ (Fin d)} {σ R δ : ℝ}
    (hxStar : xStar ∈ X) (hσ : 0 ≤ σ) (hR : 0 ≤ R) (hδ0 : 0 < δ) (hx₁ : ∀ ω, x 1 ω = x₁)
    (htraj : ∀ᵐ ω ∂μ, IsGradTransformTraj η T (fun s ↦ x s ω) (fun s ↦ g s ω)
      (fun s ↦ u s ω) (fun s ↦ Δ s ω))
    (hx_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (x t))
    (hg_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hgbar : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ,
      (μ[g t | ℱ t]) ω ∈ Optimization.subdiffOn X (f t) (x t ω))
    (hu : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ Γ t)
    (hx_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖x t ω - xStar‖ ≤ R)
    (hξ_subG : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussianVec (ℱ t) μ (fun ω ↦ g t ω - (μ[g t | ℱ t]) ω) σ)
    (hD_mono : MonotoneOn D (Set.Icc 1 (T + 1)))
    (hΔ_prob : 1 - δ ≤ μ.real {ω | ∀ t ∈ Finset.Icc 1 (T + 1), ‖Δ t ω‖ ≤ D t}) :
    1 - 2 * δ ≤ μ.real {ω | avgRegret f (fun s ↦ x s ω) xStar T ≤
      (2 * η * D (T + 1) / T) * (∑ t ∈ Finset.Icc 1 T, Γ t) +
        (η / (2 * T)) * (∑ t ∈ Finset.Icc 1 T, Γ t ^ 2) +
        ‖x₁ - xStar‖ ^ 2 / (2 * η * T) + (D (T + 1) / T) * ‖x₁ - xStar‖ +
        (Real.sqrt 2 * R * σ / Real.sqrt T) * Real.log (2 / δ)} := by
  by_cases hδ_half : 1 / 2 ≤ δ
  · exact (by linarith : 1 - 2 * δ ≤ 0).trans measureReal_nonneg
  push Not at hδ_half
  have hexp_le : Real.exp 1 ≤ 4 := by
    have hm := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (-1 / 2)] : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2))
      (Real.exp_pos (1 / 2)).le
    rw [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.exp_zero] at hm
    calc Real.exp 1 = Real.exp (1 / 2) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      _ ≤ 2 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 2
      _ = 4 := by norm_num
  have hlog_gt_one : 1 < Real.log (2 / δ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (hexp_le.trans_lt ((lt_div_iff₀ hδ0).mpr (by linarith)))
  have hsqrt_le_log : Real.sqrt (Real.log (2 / δ)) ≤ Real.log (2 / δ) :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (by linarith)]; nlinarith) (by linarith)
  refine (gradTransform_highProb_regret_le_sqrt_log hη hT hxStar hσ hR hδ0 (by linarith)
    hx₁ htraj hx_meas hg_meas hgbar hu hx_bdd hξ_subG hD_mono hΔ_prob).trans
    (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have : 0 ≤ Real.sqrt 2 * R * σ / Real.sqrt T := by positivity
  exact hω.trans (by nlinarith)

/-! ### 5. Errata counterexample and post-lemma remarks -/

/-- Compiling 5-atom finite-probability counterexample (`d = 1`, `T = 1`) refuting the missing-`+`
product expression in the single-column display of the high-probability regret bound. -/
theorem exists_counterexample_gtlemma_item2_missing_plus :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (X : Set (EuclideanSpace ℝ (Fin 1)))
      (f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ) (η : ℝ) (T : ℕ)
      (x g u Δ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (D Γ : ℕ → ℝ)
      (x₁ xStar : EuclideanSpace ℝ (Fin 1)) (σ R δ : ℝ),
      0 < η ∧ 1 ≤ T ∧ Convex ℝ X ∧ (∀ t, ConvexOn ℝ X (f t)) ∧ xStar ∈ X ∧
      0 ≤ σ ∧ 0 ≤ R ∧ 0 < δ ∧ (∀ ω, x 1 ω = x₁) ∧
      (∀ᵐ ω ∂μ, IsGradTransformTraj η T (fun s ↦ x s ω) (fun s ↦ g s ω)
        (fun s ↦ u s ω) (fun s ↦ Δ s ω)) ∧
      (∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (x t)) ∧
      (∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (g t)) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ,
        (μ[g t | ℱ t]) ω ∈ Optimization.subdiffOn X (f t) (x t ω)) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ Γ t) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖x t ω - xStar‖ ≤ R) ∧
      (∀ t ∈ Finset.Icc 1 T,
        IsCondSubgaussianVec (ℱ t) μ (fun ω ↦ g t ω - (μ[g t | ℱ t]) ω) σ) ∧
      MonotoneOn D (Set.Icc 1 (T + 1)) ∧
      1 - δ ≤ μ.real {ω | ∀ t ∈ Finset.Icc 1 (T + 1), ‖Δ t ω‖ ≤ D t} ∧
      μ.real {ω | avgRegret f (fun s ↦ x s ω) xStar T ≤
        (2 * η * D (T + 1) / T) * (∑ t ∈ Finset.Icc 1 T, Γ t) +
          (η / (2 * T)) * (∑ t ∈ Finset.Icc 1 T, Γ t ^ 2) + ‖x₁ - xStar‖ ^ 2 / (2 * η * T) +
          ((D (T + 1) / T) * ‖x₁ - xStar‖) *
            ((Real.sqrt 2 * R * σ / Real.sqrt T) * Real.log (2 / δ))} < 1 - 2 * δ := by
  let μ : Measure (Fin 5) := (5 : ℝ≥0∞)⁻¹ • Measure.count
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [smul_apply, Measure.count_univ, smul_eq_mul]; norm_num [ENNReal.inv_mul_cancel]⟩
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace (Fin 5)) :=
    { seq := fun n ↦ if n ≤ 1 then ⊥ else ⊤, le' := fun _ ↦ le_top
      mono' := fun i j hij ↦ by
        change (if i ≤ 1 then ⊥ else ⊤) ≤ (if j ≤ 1 then ⊥ else ⊤)
        split_ifs <;> simp_all [le_top]; omega }
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {z | z 0 ∈ Set.Icc 0 1}
  let f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ z ↦ z 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let ξ₀ : Fin 5 → EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ WithLp.toLp 2 ![if k = 0 then (4 : ℝ) else -1]
  let g : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 1) := fun _ k ↦ x₁ + ξ₀ k
  let Δ : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 1) :=
    fun t k ↦ if t ≤ 1 then 0 else ((t - 1 : ℕ) : ℝ) • g 1 k
  have hX_conv : Convex ℝ X := fun a ha b hb _ _ _ _ _ ↦ by
    simp only [X, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at ha hb ⊢; constructor <;> nlinarith
  have hμ_atom : ∀ k : Fin 5, μ.real {k} = 1 / 5 := fun _ ↦ by simp [Measure.real, μ, smul_apply]
  have hcond_g : μ[g 1 | ℱ 1] = fun _ ↦ x₁ := by
    rw [show ℱ 1 = ⊥ by simp [ℱ], condExp_bot]; ext _ i; fin_cases i
    rw [integral_fintype Integrable.of_finite]
    simp [hμ_atom, g, x₁, ξ₀, Fin.sum_univ_five]; norm_num
  have hsubG : IsCondSubgaussianVec (ℱ 1) μ (fun k ↦ g 1 k - (μ[g 1 | ℱ 1]) k) (5 / 2) := by
    rw [show (fun k ↦ g 1 k - (μ[g 1 | ℱ 1]) k) = ξ₀ by ext k i; rw [hcond_g]; simp [g],
      isCondSubgaussianVec_iff, show ℱ 1 = ⊥ by simp [ℱ]]
    let Z : Fin 5 → ℝ := fun k ↦ ξ₀ k 0
    have hZ_hoeff : HasSubgaussianMGF Z ((‖(4 : ℝ) - (-1)‖₊ / 2) ^ 2) μ := by
      refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        (Measurable.aemeasurable (by fun_prop)) (Filter.Eventually.of_forall fun k ↦ ?_) ?_
      · fin_cases k <;> simp [Z, ξ₀] <;> norm_num
      · rw [integral_fintype Integrable.of_finite]
        simp [hμ_atom, Z, ξ₀, Fin.sum_univ_five]; norm_num
    refine ⟨fun _ ↦ Integrable.of_finite, fun v ↦ ?_⟩
    rw [condExp_bot]; refine Filter.Eventually.of_forall fun _ ↦ ?_
    rw [show (fun k ↦ Real.exp ⟪ξ₀ k, v⟫_ℝ) = fun k ↦ Real.exp (v 0 * Z k) by
      ext k; simp [Z, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]]
    have hmgf := hZ_hoeff.mgf_le (v 0); rw [mgf] at hmgf
    refine hmgf.trans_eq ?_; congr 1; push_cast
    rw [show ‖v‖ ^ 2 = (v 0) ^ 2 by rw [EuclideanSpace.real_norm_sq_eq]; simp]; norm_num
  refine ⟨Fin 5, ⊤, μ, hprob, ℱ, X, f, 10, 1, fun _ _ ↦ x₁, g, fun _ _ ↦ 0, Δ,
    fun _ ↦ 0, fun _ ↦ 0, x₁, 0, 5 / 2, 1, 1 / 5,
    by norm_num, le_rfl, hX_conv, fun _ ↦ ⟨hX_conv, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]⟩, by simp [X],
    by norm_num, zero_le_one, by norm_num, fun _ ↦ rfl,
    Filter.Eventually.of_forall fun _ ↦ ?_, fun _ _ ↦ stronglyMeasurable_const,
    fun t ht ↦ ?_, fun t ht ↦ Filter.Eventually.of_forall fun _ ↦ ?_,
    fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp,
    fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ ?_, fun t ht ↦ ?_,
    fun _ _ _ _ _ ↦ le_rfl, ?_, ?_⟩
  · rw [isGradTransformTraj_iff]; refine ⟨by simp [Δ], fun _ _ ↦ by simp, fun t ht ↦ ?_⟩
    obtain rfl : t = 1 := by simp only [Finset.mem_Icc] at ht; omega
    simp [Δ]
  · obtain rfl : t = 1 := by simp only [Finset.mem_Icc] at ht; omega
    rw [show ℱ 2 = ⊤ by simp [ℱ]]; exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  · obtain rfl : t = 1 := by simp only [Finset.mem_Icc] at ht; omega
    rw [hcond_g, Optimization.mem_subdiffOn_iff (by simp [X, x₁])]
    intro y _; simp [f, x₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  · rw [sub_zero, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
    simp [x₁]
  · obtain rfl : t = 1 := by simp only [Finset.mem_Icc] at ht; omega
    exact hsubG
  · have hsub : ({0}ᶜ : Set (Fin 5)) ⊆ {k | ∀ t ∈ Finset.Icc 1 2, ‖Δ t k‖ ≤ 0} := fun k hk _ _ ↦ by
      have hg0 : g 1 k = 0 := by ext i; fin_cases i; simp [g, x₁, ξ₀, show k ≠ 0 by simpa using hk]
      simp [Δ, hg0]
    have hcard : μ.real ({0}ᶜ : Set (Fin 5)) = 4 / 5 := by
      rw [measureReal_compl (MeasurableSet.singleton 0), probReal_univ, hμ_atom 0]; norm_num
    exact (by norm_num : (1 : ℝ) - 1 / 5 ≤ 4 / 5).trans
      (hcard.symm.trans_le (measureReal_mono hsub))
  · have hemp : {ω : Fin 5 | avgRegret f (fun _ ↦ x₁) 0 1 ≤
        (2 * 10 * (fun _ : ℕ ↦ (0 : ℝ)) (1 + 1) / (1 : ℕ)) *
            (∑ t ∈ Finset.Icc 1 1, (fun _ : ℕ ↦ (0 : ℝ)) t) +
          (10 / (2 * (1 : ℕ))) * (∑ t ∈ Finset.Icc 1 1, (fun _ : ℕ ↦ (0 : ℝ)) t ^ 2) +
          ‖x₁ - 0‖ ^ 2 / (2 * 10 * (1 : ℕ)) +
          (((fun _ : ℕ ↦ (0 : ℝ)) (1 + 1) / (1 : ℕ)) * ‖x₁ - 0‖) *
            ((Real.sqrt 2 * 1 * (5 / 2) / Real.sqrt (1 : ℕ)) * Real.log (2 / (1 / 5)))} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [show avgRegret f (fun _ ↦ x₁) 0 1 = 1 by simp [avgRegret_def, f, x₁],
        show ‖x₁ - 0‖ ^ 2 = 1 by rw [sub_zero, EuclideanSpace.real_norm_sq_eq]; simp [x₁]]
      norm_num
    rw [hemp, measureReal_empty]; norm_num

/-- Deterministic witness (`f_t = 0`, `g_t = 0`, `u_t = -e_0`) with `avgRegret = 0` for all `T ≥ 1`
while `‖Δ_{T+1}‖ = T` grows linearly. -/
theorem exists_unbounded_carry_zero_regret :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1))) (f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (x g u Δ : ℕ → EuclideanSpace ℝ (Fin 1)) (xStar : EuclideanSpace ℝ (Fin 1)),
      Convex ℝ X ∧ (∀ t, ConvexOn ℝ X (f t)) ∧ xStar ∈ X ∧
      (∀ T, 1 ≤ T → IsGradTransformTraj 1 T x g u Δ) ∧
      (∀ T, 1 ≤ T → avgRegret f x xStar T = 0) ∧
      (∀ T, 1 ≤ T → ‖Δ (T + 1)‖ = (T : ℝ)) := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let seq : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ if t ≤ 1 then 0 else ((t - 1 : ℕ) : ℝ) • e0
  have hstep : ∀ t, 1 ≤ t → seq (t + 1) = seq t - (-e0) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | _
    · simp [seq]
    · simp only [seq, show ¬(t + 1 ≤ 1) by omega, show ¬(t ≤ 1) by omega, ↓reduceIte,
        Nat.add_sub_cancel, sub_neg_eq_add]
      rw [show ((t : ℕ) : ℝ) = ((t - 1 : ℕ) : ℝ) + 1 by
        conv_lhs => rw [show t = (t - 1) + 1 by omega]
        push_cast; ring, add_smul, one_smul]
  refine ⟨Set.univ, fun _ _ ↦ 0, seq, fun _ ↦ 0, fun _ ↦ -e0, seq, 0, convex_univ,
    fun _ ↦ convexOn_const 0 convex_univ, Set.mem_univ 0, fun T _ ↦ ?_,
    fun _ _ ↦ by simp [avgRegret_def], fun T _ ↦ ?_⟩
  · rw [isGradTransformTraj_iff]
    exact ⟨by simp [seq], fun t ht ↦ by simpa using hstep t (Finset.mem_Icc.mp ht).1,
      fun t ht ↦ by simpa using hstep t (Finset.mem_Icc.mp ht).1⟩
  · simp only [seq, show ¬(T + 1 ≤ 1) by omega, ↓reduceIte, Nat.add_sub_cancel,
      norm_smul, Real.norm_natCast]
    rw [show ‖e0‖ = 1 by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]; simp [e0],
      mul_one]

/-- Asymptotic convergence remark: when `D_t` is non-decreasing with `D_{T+1} / T → 0` and
`‖u_t‖ ≤ Γ`, choosing `η_T = (√T * √(max 1 D_{T+1}))⁻¹` sends `max 0 (𝔼[R_T]) → 0` as `T → ∞`. -/
theorem tendsto_expected_regret_zero_of_sublinear_carry {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Set E} {f : ℕ → E → ℝ} {x g u Δ : ℕ → ℕ → Ω → E} {D : ℕ → ℝ} {Γ R : ℝ}
    {x₁ : E} {xStar : ℕ → E}
    (hΓ : 0 ≤ Γ) (hx₁ : ∀ T : ℕ, 1 ≤ T → ∀ ω, x T 1 ω = x₁)
    (hxStar : ∀ T : ℕ, 1 ≤ T → xStar T ∈ X ∧ ‖x₁ - xStar T‖ ≤ R)
    (htraj : ∀ T : ℕ, 1 ≤ T → ∀ᵐ ω ∂μ,
      IsGradTransformTraj (Real.sqrt (T : ℝ) * Real.sqrt (max 1 (D (T + 1))))⁻¹ T
        (fun s ↦ x T s ω) (fun s ↦ g T s ω) (fun s ↦ u T s ω) (fun s ↦ Δ T s ω))
    (hx_meas : ∀ T : ℕ, 1 ≤ T → ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (x T t))
    (hg_int : ∀ T : ℕ, 1 ≤ T → ∀ t ∈ Finset.Icc 1 T, Integrable (g T t) μ)
    (hgbar : ∀ T : ℕ, 1 ≤ T → ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ,
      (μ[g T t | ℱ t]) ω ∈ Optimization.subdiffOn X (f t) (x T t ω))
    (hu : ∀ T : ℕ, 1 ≤ T → ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖u T t ω‖ ≤ Γ)
    (hD_mono : MonotoneOn D (Set.Ici 1))
    (hD_sublin : Tendsto (fun T : ℕ ↦ D (T + 1) / (T : ℝ)) atTop (𝓝 0))
    (hΔ_int : ∀ T : ℕ, 1 ≤ T → ∀ t ∈ Finset.Icc 1 (T + 1), Integrable (fun ω ↦ ‖Δ T t ω‖) μ)
    (hΔ_le : ∀ T : ℕ, 1 ≤ T → ∀ t ∈ Finset.Icc 1 (T + 1), ∫ ω, ‖Δ T t ω‖ ∂μ ≤ D t)
    (hreg_int : ∀ T : ℕ, 1 ≤ T →
      Integrable (fun ω ↦ avgRegret f (fun s ↦ x T s ω) (xStar T) T) μ) :
    Tendsto (fun T : ℕ ↦ max 0 (∫ ω, avgRegret f (fun s ↦ x T s ω) (xStar T) T ∂μ))
      atTop (𝓝 0) := by
  have hR_nn : 0 ≤ R := (norm_nonneg _).trans (hxStar 1 le_rfl).2
  let B : ℕ → ℝ := fun T ↦
    2 * Γ * (Real.sqrt (max 1 (D (T + 1))) / Real.sqrt (T : ℝ)) +
      (Γ ^ 2 / 2) * (Real.sqrt (T : ℝ) * Real.sqrt (max 1 (D (T + 1))))⁻¹ +
      (R ^ 2 / 2) * (Real.sqrt (max 1 (D (T + 1))) / Real.sqrt (T : ℝ)) + R * (D (T + 1) / (T : ℝ))
  have h1_div : Tendsto (fun T : ℕ ↦ (1 : ℝ) / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hM_div_T : Tendsto (fun T : ℕ ↦ max 1 (D (T + 1)) / (T : ℝ)) atTop (𝓝 0) := by
    rw [show (fun T : ℕ ↦ max 1 (D (T + 1)) / (T : ℝ)) =
        fun T : ℕ ↦ max ((1 : ℝ) / (T : ℝ)) (D (T + 1) / (T : ℝ)) by
      ext T; rcases le_total (1 : ℝ) (D (T + 1)) with hle | hle
      · rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right hle (Nat.cast_nonneg T))]
      · rw [max_eq_left hle, max_eq_left (div_le_div_of_nonneg_right hle (Nat.cast_nonneg T))]]
    simpa using h1_div.max hD_sublin
  have hsqrt_ratio : Tendsto (fun T : ℕ ↦ Real.sqrt (max 1 (D (T + 1))) / Real.sqrt (T : ℝ))
      atTop (𝓝 0) := by
    refine Tendsto.congr' (by
      filter_upwards [eventually_ge_atTop 1] with T _
      exact Real.sqrt_div (le_trans zero_le_one (le_max_left _ _)) _)
      (by simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hM_div_T)
  have hinv_prod : Tendsto (fun T : ℕ ↦
      (Real.sqrt (T : ℝ) * Real.sqrt (max 1 (D (T + 1))))⁻¹) atTop (𝓝 0) := by
    have h1_sqrt : Tendsto (fun T : ℕ ↦ (Real.sqrt (T : ℝ))⁻¹) atTop (𝓝 0) := by
      rw [show (fun T : ℕ ↦ (Real.sqrt (T : ℝ))⁻¹) =
        fun T : ℕ ↦ Real.sqrt ((1 : ℝ) / (T : ℝ)) by ext T; simp]
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1_div
    refine squeeze_zero (fun _ ↦ by positivity) (fun T ↦ ?_) h1_sqrt
    by_cases hT0 : T = 0; · simp [hT0]
    exact inv_anti₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
      (le_mul_of_one_le_right (Real.sqrt_nonneg _)
        (Real.one_le_sqrt.mpr (le_max_left 1 (D (T + 1)))))
  have hB_tendsto : Tendsto B atTop (𝓝 0) := by
    simpa [B] using (((hsqrt_ratio.const_mul (2 * Γ)).add (hinv_prod.const_mul (Γ ^ 2 / 2))).add
      (hsqrt_ratio.const_mul (R ^ 2 / 2))).add (hD_sublin.const_mul R)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_tendsto
    (Filter.Eventually.of_forall fun _ ↦ le_max_left _ _) ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  let sT : ℝ := Real.sqrt (T : ℝ); let sM : ℝ := Real.sqrt (max 1 (D (T + 1)))
  let η : ℝ := (sT * sM)⁻¹; have hη : 0 < η := by positivity
  have hmono_Icc : MonotoneOn D (Set.Icc 1 (T + 1)) := hD_mono.mono fun _ h ↦ h.1
  have hD_nn : 0 ≤ D (T + 1) :=
    ((integral_nonneg fun _ ↦ norm_nonneg _).trans
      (hΔ_le T hT 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))).trans
      (hmono_Icc ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩ (by omega))
  refine max_le (by dsimp [B]; positivity)
    ((gradTransform_expected_regret_le hη hT (hxStar T hT).1 (hx₁ T hT) (htraj T hT)
      (hx_meas T hT) (hg_int T hT) (hgbar T hT) (hu T hT) hmono_Icc (hΔ_int T hT) (hΔ_le T hT)
      (hreg_int T hT)).trans ?_)
  have hcard : (Finset.Icc 1 T).card = T := by simp
  have hsqT : sT * sT = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
  have hsqM : sM * sM = max 1 (D (T + 1)) :=
    Real.mul_self_sqrt (le_trans zero_le_one (le_max_left _ _))
  have hsT_ne : sT ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
  have hsM_ne : sM ≠ 0 := (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).ne'
  have ht1 : (2 * η * D (T + 1) / T) * (∑ _t ∈ Finset.Icc 1 T, Γ) ≤ 2 * Γ * (sM / sT) := by
    rw [show ∑ _t ∈ Finset.Icc 1 T, Γ = (T : ℝ) * Γ by simp [hcard, nsmul_eq_mul],
      show (2 * η * D (T + 1) / T) * ((T : ℝ) * Γ) = 2 * Γ * (η * D (T + 1)) by
        field_simp [hT_pos.ne']]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_max_right 1 (D (T + 1))) hη.le) (by positivity)).trans_eq ?_
    congr 1; dsimp [η]; rw [← hsqM]; field_simp [hsT_ne, hsM_ne]
  have ht2 : (η / (2 * T)) * (∑ _t ∈ Finset.Icc 1 T, Γ ^ 2) = (Γ ^ 2 / 2) * (sT * sM)⁻¹ := by
    rw [show ∑ _t ∈ Finset.Icc 1 T, Γ ^ 2 = (T : ℝ) * Γ ^ 2 by simp [hcard, nsmul_eq_mul]]
    dsimp [η]; field_simp [hT_pos.ne']
  have ht3 : ‖x₁ - xStar T‖ ^ 2 / (2 * η * T) ≤ (R ^ 2 / 2) * (sM / sT) := by
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hxStar T hT).2 2)
      (by positivity)).trans_eq ?_
    dsimp [η]; rw [← hsqT]; field_simp [hsT_ne, hsM_ne]
  have ht4 : (D (T + 1) / (T : ℝ)) * ‖x₁ - xStar T‖ ≤ R * (D (T + 1) / (T : ℝ)) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hxStar T hT).2 (div_nonneg hD_nn hT_pos.le)
  dsimp only [B]; change _ ≤ 2 * Γ * (sM / sT) + (Γ ^ 2 / 2) * (sT * sM)⁻¹ +
    (R ^ 2 / 2) * (sM / sT) + R * (D (T + 1) / (T : ℝ))
  linarith

end Papers.arxiv_2302_02971
