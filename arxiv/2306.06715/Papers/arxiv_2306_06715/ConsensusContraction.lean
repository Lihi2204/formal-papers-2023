module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Costantini, Giovanni Neglia,
   Thrasyvoulos Spyropoulos, "FedDec: Peer-to-peer Aided Federated Learning", arXiv:2306.06715
   (v1), https://arxiv.org/abs/2306.06715v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2306_06715.Defs

import Papers.arxiv_2306_06715.UsefulBounds

/-!
# Deterministic Optimization Progress and Consensus Contraction for FedDec

Establishes the deterministic algebraic and geometric steps underlying Appendix A.2
(`versions/arxiv/8_A2_proofs.tex`) of `arXiv:2306.06715v1`:
1. One-step deterministic descent of the agent-averaged iterate toward the global minimizer
   (`norm_avg_grad_sq_le`, `neg_two_inner_avg_sub_grad_le`, `heterogeneity_term_le`,
   `bound_avg_to_optim_pointwise`).
2. Coordinatewise mixing Gram identity, spectral-gap Rayleigh contraction, half-step Young/centering
   bound, and the multi-step consensus drift recurrence across server synchronization rounds
   (`sum_norm_fedDecMix_sub_avg_sq_eq`, `sum_coord_quad_le_secondEigenvalueAbs`,
   `lam2_mul_sum_norm_fedDecXHalf_sub_avg_sq_le`, `consensus_drift_recurrence_Z`,
   `consensus_drift_recurrence_X`, `consensus_drift_recurrence`).

## Main declarations

- **Deterministic one-step optimization progress (Lemma 1 steps)**:
  - `Papers.arxiv_2306_06715.norm_avg_grad_sq_le`:
    $\|\frac{1}{n}\sum_i \nabla F_i(\mathbf{z}_i)\|^2 \le \frac{1}{n}\sum_i 2L(F_i(\mathbf{z}_i) -
    F_i(\mathbf{z}_i^*))$.
  - `Papers.arxiv_2306_06715.neg_two_inner_avg_sub_grad_le`: inner-product cross-term upper bound
    combining Cauchy–Schwarz/AM–GM and $\mu$-strong convexity.
  - `Papers.arxiv_2306_06715.heterogeneity_term_le`: heterogeneity bound on
    $4L\eta^2 \frac{1}{n}\sum_i(F_i(\mathbf{z}_i) - F_i(\mathbf{z}_i^*)) -
    2\eta \frac{1}{n}\sum_i(F_i(\mathbf{z}_i) - F_i(\mathbf{z}^*))$ for $0 \le \eta \le 1/(4L)$.
  - `Papers.arxiv_2306_06715.bound_avg_to_optim_pointwise`: deterministic contraction of
    $\|\overline{\mathbf{z}} - \mathbf{z}^* - \frac{\eta}{n}\sum_i \nabla F_i(\mathbf{z}_i)\|^2$.
- **Deterministic consensus contraction & drift recurrence (Lemmas 2–3 steps)**:
  - `Papers.arxiv_2306_06715.sum_norm_fedDecMix_sub_avg_sq_eq`: coordinatewise quadratic-form
    identity for symmetric doubly-stochastic mixing.
  - `Papers.arxiv_2306_06715.sum_coord_quad_le_secondEigenvalueAbs`: coordinatewise spectral-gap
    Rayleigh bound via `Matrix.secondEigenvalueAbs`.
  - `Papers.arxiv_2306_06715.lam2_mul_sum_norm_fedDecXHalf_sub_avg_sq_le`: one-step half-iterate
    consensus bound with $\alpha = |\widehat{\lambda}_2| / (1 - |\widehat{\lambda}_2|)$.
  - `Papers.arxiv_2306_06715.consensus_drift_recurrence_Z`,
    `Papers.arxiv_2306_06715.consensus_drift_recurrence_X`,
    `Papers.arxiv_2306_06715.consensus_drift_recurrence`: unrolled $H$-step consensus drift bounds
    $4 \eta_t^2 \alpha H n G^2$ between server broadcasts.

## Source correspondence

- `versions/arxiv/8_A2_proofs.tex` (eq. (15), lines 25–76 for Lemma 1; lines 98–150 for Lemma 2;
  lines 154–165 for Lemma 3).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2306_06715

open scoped RealInnerProductSpace Matrix BigOperators
open Finset

/-! ### Section 1: Deterministic One-Step Optimization Progress -/

section OptimizationProgress

private lemma norm_avg_sq_le {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : Fin n → E) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, v i‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 := by
  let vbar : E := (n : ℝ)⁻¹ • ∑ j : Fin n, v j
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum_orth : ∑ i : Fin n, ⟪v i - vbar, vbar⟫ = 0 := by
    simp only [inner_sub_left, sum_sub_distrib, ← sum_inner]
    have hcard : ∑ _ : Fin n, vbar = ∑ j : Fin n, v j := by
      rw [sum_const, card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      dsimp only [vbar]
      rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
    rw [hcard, sub_self]
  have hid : ∑ i : Fin n, ‖v i‖ ^ 2 =
      ∑ i : Fin n, ‖v i - vbar‖ ^ 2 + (n : ℝ) * ‖vbar‖ ^ 2 := by
    calc ∑ i : Fin n, ‖v i‖ ^ 2
        = ∑ i : Fin n, ‖(v i - vbar) + vbar‖ ^ 2 := by
          refine sum_congr rfl fun i _ ↦ ?_; rw [sub_add_cancel]
      _ = ∑ i : Fin n, (‖v i - vbar‖ ^ 2 + 2 * ⟪v i - vbar, vbar⟫ + ‖vbar‖ ^ 2) :=
          sum_congr rfl fun _ _ ↦ norm_add_sq_real _ _
      _ = ∑ i : Fin n, ‖v i - vbar‖ ^ 2 + 2 * ∑ i : Fin n, ⟪v i - vbar, vbar⟫ +
            ∑ _ : Fin n, ‖vbar‖ ^ 2 := by
          simp only [sum_add_distrib, mul_sum]
      _ = ∑ i : Fin n, ‖v i - vbar‖ ^ 2 + (n : ℝ) * ‖vbar‖ ^ 2 := by
          rw [hsum_orth, mul_zero, add_zero, sum_const, card_fin, nsmul_eq_mul]
  have hdiff_nn : 0 ≤ ∑ i : Fin n, ‖v i - vbar‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : (n : ℝ) * ‖vbar‖ ^ 2 ≤ ∑ i : Fin n, ‖v i‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hn_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hmul

/-- Squared norm bound on the agent-averaged gradient (eq. (16),
`8_A2_proofs.tex:33-38`): for `L`-smooth local objectives `F i` with global minimizers
`zLocalStar i`, `‖(n : ℝ)⁻¹ • ∑ i, gradient (F i) (z i)‖ ^ 2` is at most
`(n : ℝ)⁻¹ * ∑ i, 2 * L * (F i (z i) - F i (zLocalStar i))`. -/
theorem norm_avg_grad_sq_le {d n : ℕ} [NeZero n] {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    {zLocalStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hzLocalStar : ∀ i, IsMinOn (F i) Set.univ (zLocalStar i))
    (z : Fin n → EuclideanSpace ℝ (Fin d)) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, gradient (F i) (z i)‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, 2 * L * (F i (z i) - F i (zLocalStar i)) := by
  refine (norm_avg_sq_le (fun i ↦ gradient (F i) (z i))).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact sum_le_sum fun i _ ↦ norm_gradient_sq_le_two_mul_sub (hF_smooth i) (hzLocalStar i) (z i)

/-- Cross-term upper bound for the one-step averaged descent (`8_A2_proofs.tex:41-49, 70-72`),
combining weighted Cauchy–Schwarz/AM–GM at parameter `η > 0`, `μ`-strong convexity (`μ > 0`), and
convexity of the squared norm across agents. -/
theorem neg_two_inner_avg_sub_grad_le {d n : ℕ} [NeZero n] {L μ : ℝ} (hμ : 0 < μ)
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    (hF_conv : ∀ i, StrongConvexOn Set.univ μ (F i))
    (zStar : EuclideanSpace ℝ (Fin d))
    (z : Fin n → EuclideanSpace ℝ (Fin d))
    {η : ℝ} (hη_pos : 0 < η) :
    -2 * η * ⟪fedDecAvg n z - zStar, (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (F i) (z i)⟫ ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - fedDecAvg n z‖ ^ 2 +
        η ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (F i) (z i)‖ ^ 2) -
        2 * η * ((n : ℝ)⁻¹ * ∑ i : Fin n, (F i (z i) - F i zStar)) -
        μ * η * ‖fedDecAvg n z - zStar‖ ^ 2 := by
  let zbar := fedDecAvg n z
  have hlhs : -2 * η * ⟪zbar - zStar, (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (F i) (z i)⟫ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (-2 * η * ⟪zbar - zStar, gradient (F i) (z i)⟫) := by
    rw [real_inner_smul_right, inner_sum]
    calc -2 * η * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪zbar - zStar, gradient (F i) (z i)⟫)
        = (n : ℝ)⁻¹ * ((-2 * η) * ∑ i : Fin n, ⟪zbar - zStar, gradient (F i) (z i)⟫) := by ring
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (-2 * η * ⟪zbar - zStar, gradient (F i) (z i)⟫) := by
          rw [mul_sum]
  have hterm : ∀ i : Fin n, -2 * η * ⟪zbar - zStar, gradient (F i) (z i)⟫ ≤
      ‖z i - zbar‖ ^ 2 + η ^ 2 * ‖gradient (F i) (z i)‖ ^ 2 -
        2 * η * (F i (z i) - F i zStar) - μ * η * ‖z i - zStar‖ ^ 2 := fun i ↦ by
    have hsplit : ⟪zbar - zStar, gradient (F i) (z i)⟫ =
        ⟪zbar - z i, gradient (F i) (z i)⟫ + ⟪z i - zStar, gradient (F i) (z i)⟫ := by
      rw [← inner_add_left, sub_add_sub_cancel]
    have hcs := fact_cs_am_gm (zbar - z i) (gradient (F i) (z i)) hη_pos
    rw [norm_sub_rev zbar (z i)] at hcs
    have hcs_mul := mul_le_mul_of_nonneg_left hcs hη_pos.le
    have hcs_simp : η * ((1 / η) * ‖z i - zbar‖ ^ 2 + η * ‖gradient (F i) (z i)‖ ^ 2) =
        ‖z i - zbar‖ ^ 2 + η ^ 2 * ‖gradient (F i) (z i)‖ ^ 2 := by
      field_simp [hη_pos.ne']
    rw [hcs_simp] at hcs_mul
    have hsc := (hF_conv i).add_inner_add_half_le_of_hasFDerivAt
      ((hF_smooth i).hasFDerivAt (z i)) zStar
    rw [norm_sub_rev zStar (z i), real_inner_comm,
      show zStar - z i = -(z i - zStar) by abel, inner_neg_left] at hsc
    have hsc_mul : -2 * η * ⟪z i - zStar, gradient (F i) (z i)⟫ ≤
        -2 * η * (F i (z i) - F i zStar) - μ * η * ‖z i - zStar‖ ^ 2 := by
      nlinarith [hη_pos]
    rw [hsplit]
    linarith
  have hsum_le : (n : ℝ)⁻¹ * ∑ i : Fin n, (-2 * η * ⟪zbar - zStar, gradient (F i) (z i)⟫) ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - zbar‖ ^ 2 +
        η ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (F i) (z i)‖ ^ 2) -
        2 * η * ((n : ℝ)⁻¹ * ∑ i : Fin n, (F i (z i) - F i zStar)) -
        μ * η * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - zStar‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left
      (sum_le_sum (s := (univ : Finset (Fin n))) fun i _ ↦ hterm i)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    refine h1.trans_eq ?_
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    ring
  have havg_sub : (n : ℝ)⁻¹ • ∑ i : Fin n, (z i - zStar) = zbar - zStar := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [sum_sub_distrib, smul_sub, sum_const, card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hn0, one_smul, ← fedDecAvg_def]
  have hjensen : ‖zbar - zStar‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - zStar‖ ^ 2 := by
    rw [← havg_sub]
    exact norm_avg_sq_le fun i ↦ z i - zStar
  have hμ_term : μ * η * ‖zbar - zStar‖ ^ 2 ≤
      μ * η * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - zStar‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hjensen (mul_nonneg hμ.le hη_pos.le)
  change -2 * η * ⟪zbar - zStar, (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (F i) (z i)⟫ ≤
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - zbar‖ ^ 2 +
      η ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (F i) (z i)‖ ^ 2) -
      2 * η * ((n : ℝ)⁻¹ * ∑ i : Fin n, (F i (z i) - F i zStar)) -
      μ * η * ‖zbar - zStar‖ ^ 2
  rw [hlhs]
  linarith

/-- Heterogeneity residual bound (`8_A2_proofs.tex:64-75`) for stepsize `0 ≤ η ≤ 1 / (4 * L)` under
`L`-smoothness (`0 < L`), `μ`-strong convexity (`0 < μ`), global optimality of `zStar` for
`fedDecGlobalCost F`, and local optimality of `zLocalStar i` for each `F i`. -/
theorem heterogeneity_term_le {d n : ℕ} {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    (hF_conv : ∀ i, StrongConvexOn Set.univ μ (F i))
    {zStar : EuclideanSpace ℝ (Fin d)}
    (hzStar : IsMinOn (fedDecGlobalCost F) Set.univ zStar)
    {zLocalStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hzLocalStar : ∀ i, IsMinOn (F i) Set.univ (zLocalStar i))
    (z : Fin n → EuclideanSpace ℝ (Fin d))
    {η : ℝ} (hη0 : 0 ≤ η) (hηL : η ≤ 1 / (4 * L)) :
    4 * L * η ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (F i (z i) - F i (zLocalStar i))) -
        2 * η * ((n : ℝ)⁻¹ * ∑ i : Fin n, (F i (z i) - F i zStar)) ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - fedDecAvg n z‖ ^ 2 +
        6 * L * η ^ 2 * fedDecHeterogeneity F zStar zLocalStar := by
  rcases hη0.eq_or_lt with rfl | hη_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      sub_zero, add_zero]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  · let zbar := fedDecAvg n z
    have h4Lη : 4 * L * η ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hηL (by positivity : 0 ≤ 4 * L)
      rwa [mul_one_div_cancel (by positivity : 4 * L ≠ 0)] at hmul
    let γη : ℝ := 2 * η * (1 - 2 * L * η)
    have hγη_pos : 0 < γη := mul_pos (by linarith) (by linarith)
    have hlhs_eq :
        4 * L * η ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (F i (z i) - F i (zLocalStar i))) -
            2 * η * ((n : ℝ)⁻¹ * ∑ i : Fin n, (F i (z i) - F i zStar)) =
          -γη * ((n : ℝ)⁻¹ * ∑ i : Fin n, (F i (z i) - F i zStar)) +
            4 * L * η ^ 2 * fedDecHeterogeneity F zStar zLocalStar := by
      have hsplit_sum : ∑ i : Fin n, (F i (z i) - F i (zLocalStar i)) =
          ∑ i : Fin n, (F i (z i) - F i zStar) +
            ∑ i : Fin n, (F i zStar - F i (zLocalStar i)) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ ↦ by ring
      rw [hsplit_sum, fedDecHeterogeneity_def]
      dsimp only [γη]
      ring
    have hpoint : ∀ i : Fin n, -(F i (z i) - F i zStar) ≤
        (1 / (2 * η)) * ‖z i - zbar‖ ^ 2 + (η * L - 1) * (F i zbar - F i zStar) +
          η * L * (F i zStar - F i (zLocalStar i)) := fun i ↦ by
      have hsc := (hF_conv i).add_inner_add_half_le_of_hasFDerivAt
        ((hF_smooth i).hasFDerivAt zbar) (z i)
      have hμ_nn : 0 ≤ μ / 2 * ‖z i - zbar‖ ^ 2 :=
        mul_nonneg (div_nonneg hμ.le zero_le_two) (sq_nonneg _)
      have hconv_i : F i zbar - F i (z i) ≤ -⟪z i - zbar, gradient (F i) zbar⟫ := by
        rw [real_inner_comm] at hsc
        linarith
      have hcs := fact_cs_am_gm (z i - zbar) (gradient (F i) zbar) hη_pos
      have hcs_half : -⟪z i - zbar, gradient (F i) zbar⟫ ≤
          (1 / (2 * η)) * ‖z i - zbar‖ ^ 2 + (η / 2) * ‖gradient (F i) zbar‖ ^ 2 := by
        have h1 : 2 * ((1 / (2 * η)) * ‖z i - zbar‖ ^ 2) = (1 / η) * ‖z i - zbar‖ ^ 2 := by
          field_simp [hη_pos.ne']
        linarith
      have hgrad := norm_gradient_sq_le_two_mul_sub (hF_smooth i) (hzLocalStar i) zbar
      have hgrad_mul : (η / 2) * ‖gradient (F i) zbar‖ ^ 2 ≤
          η * L * (F i zbar - F i zStar) + η * L * (F i zStar - F i (zLocalStar i)) := by
        have hmul := mul_le_mul_of_nonneg_left hgrad (div_nonneg hη_pos.le zero_le_two)
        linarith
      linarith
    have havg_bound : -((n : ℝ)⁻¹ * ∑ i : Fin n, (F i (z i) - F i zStar)) ≤
        (1 / (2 * η)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - zbar‖ ^ 2) +
          (η * L - 1) * (fedDecGlobalCost F zbar - fedDecGlobalCost F zStar) +
          η * L * fedDecHeterogeneity F zStar zLocalStar := by
      have hsum : ∑ i : Fin n, -(F i (z i) - F i zStar) ≤
          ∑ i : Fin n, ((1 / (2 * η)) * ‖z i - zbar‖ ^ 2 +
            (η * L - 1) * (F i zbar - F i zStar) +
            η * L * (F i zStar - F i (zLocalStar i))) :=
        sum_le_sum fun i _ ↦ hpoint i
      have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
      rw [sum_neg_distrib, mul_neg] at hmul
      refine hmul.trans_eq ?_
      simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, fedDecGlobalCost_def,
        fedDecHeterogeneity_def]
      ring
    have hmul_γη : -γη * ((n : ℝ)⁻¹ * ∑ i : Fin n, (F i (z i) - F i zStar)) ≤
        (1 - 2 * L * η) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - zbar‖ ^ 2) +
          γη * (η * L - 1) * (fedDecGlobalCost F zbar - fedDecGlobalCost F zStar) +
          γη * η * L * fedDecHeterogeneity F zStar zLocalStar := by
      have hm := mul_le_mul_of_nonneg_left havg_bound hγη_pos.le
      have hcoeff : γη * (1 / (2 * η)) = 1 - 2 * L * η := by
        dsimp only [γη]
        field_simp [hη_pos.ne']
      calc -γη * ((n : ℝ)⁻¹ * ∑ i : Fin n, (F i (z i) - F i zStar))
          = γη * -((n : ℝ)⁻¹ * ∑ i : Fin n, (F i (z i) - F i zStar)) := by ring
        _ ≤ γη * ((1 / (2 * η)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - zbar‖ ^ 2) +
              (η * L - 1) * (fedDecGlobalCost F zbar - fedDecGlobalCost F zStar) +
              η * L * fedDecHeterogeneity F zStar zLocalStar) := hm
        _ = (γη * (1 / (2 * η))) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - zbar‖ ^ 2) +
              γη * (η * L - 1) * (fedDecGlobalCost F zbar - fedDecGlobalCost F zStar) +
              γη * η * L * fedDecHeterogeneity F zStar zLocalStar := by ring
        _ = (1 - 2 * L * η) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - zbar‖ ^ 2) +
              γη * (η * L - 1) * (fedDecGlobalCost F zbar - fedDecGlobalCost F zStar) +
              γη * η * L * fedDecHeterogeneity F zStar zLocalStar := by rw [hcoeff]
    have hdrift_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - zbar‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h1 : (1 - 2 * L * η) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - zbar‖ ^ 2) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - zbar‖ ^ 2 := by
      nlinarith [mul_pos hL hη_pos]
    have hcost_nn : 0 ≤ fedDecGlobalCost F zbar - fedDecGlobalCost F zStar :=
      sub_nonneg.mpr (hzStar (Set.mem_univ zbar))
    have h2 : γη * (η * L - 1) * (fedDecGlobalCost F zbar - fedDecGlobalCost F zStar) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hγη_pos.le (by linarith))
        hcost_nn
    have hΓ_nn : 0 ≤ fedDecHeterogeneity F zStar zLocalStar :=
      fedDecHeterogeneity_nonneg hzLocalStar
    have h3 : (γη * η * L + 4 * L * η ^ 2) * fedDecHeterogeneity F zStar zLocalStar ≤
        6 * L * η ^ 2 * fedDecHeterogeneity F zStar zLocalStar := by
      refine mul_le_mul_of_nonneg_right ?_ hΓ_nn
      dsimp only [γη]
      have hpos3 : 0 ≤ 4 * L ^ 2 * η ^ 3 := by positivity
      linarith [show 2 * η * (1 - 2 * L * η) * η * L + 4 * L * η ^ 2 =
        6 * L * η ^ 2 - 4 * L ^ 2 * η ^ 3 by ring]
    change _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - zbar‖ ^ 2 +
      6 * L * η ^ 2 * fedDecHeterogeneity F zStar zLocalStar
    rw [hlhs_eq]
    linarith

/-- Pointwise deterministic contraction of the noiseless agent-averaged gradient step toward the
global minimizer `zStar` (`8_A2_proofs.tex:25-76`): for `0 ≤ η ≤ 1 / (4 * L)`, the squared error
`‖fedDecAvg n z - zStar - η • ((n : ℝ)⁻¹ • ∑ i, gradient (F i) (z i))‖ ^ 2` is bounded by
`(1 - μ * η) * ‖fedDecAvg n z - zStar‖ ^ 2 + (2 / n) * ∑ i, ‖z i - fedDecAvg n z‖ ^ 2 +
6 * L * η ^ 2 * fedDecHeterogeneity F zStar zLocalStar`. -/
theorem bound_avg_to_optim_pointwise {d n : ℕ} [NeZero n] {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    (hF_conv : ∀ i, StrongConvexOn Set.univ μ (F i))
    {zStar : EuclideanSpace ℝ (Fin d)}
    (hzStar : IsMinOn (fedDecGlobalCost F) Set.univ zStar)
    {zLocalStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hzLocalStar : ∀ i, IsMinOn (F i) Set.univ (zLocalStar i))
    (z : Fin n → EuclideanSpace ℝ (Fin d))
    {η : ℝ} (hη0 : 0 ≤ η) (hηL : η ≤ 1 / (4 * L)) :
    ‖fedDecAvg n z - zStar - η • ((n : ℝ)⁻¹ • ∑ i : Fin n, gradient (F i) (z i))‖ ^ 2 ≤
      (1 - μ * η) * ‖fedDecAvg n z - zStar‖ ^ 2 +
        (2 / (n : ℝ)) * ∑ i : Fin n, ‖z i - fedDecAvg n z‖ ^ 2 +
        6 * L * η ^ 2 * fedDecHeterogeneity F zStar zLocalStar := by
  rcases hη0.eq_or_lt with rfl | hη_pos
  · simp only [zero_smul, sub_zero, mul_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    have hnn : 0 ≤ (2 / (n : ℝ)) * ∑ i : Fin n, ‖z i - fedDecAvg n z‖ ^ 2 :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  · let gbar : EuclideanSpace ℝ (Fin d) := (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (F i) (z i)
    have hexp : ‖fedDecAvg n z - zStar - η • gbar‖ ^ 2 =
        ‖fedDecAvg n z - zStar‖ ^ 2 + η ^ 2 * ‖gbar‖ ^ 2 +
          (-2 * η * ⟪fedDecAvg n z - zStar, gbar⟫) := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη_pos.le, real_inner_smul_right,
        mul_pow]
      ring
    have hA : η ^ 2 * ‖gbar‖ ^ 2 ≤
        2 * L * η ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (F i (z i) - F i (zLocalStar i))) := by
      have hm := mul_le_mul_of_nonneg_left (norm_avg_grad_sq_le hF_smooth hzLocalStar z)
        (sq_nonneg η)
      refine hm.trans_eq ?_
      simp only [← mul_sum]
      ring
    have hB := neg_two_inner_avg_sub_grad_le hμ hF_smooth hF_conv zStar z hη_pos
    have hB_grad : η ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (F i) (z i)‖ ^ 2) ≤
        2 * L * η ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (F i (z i) - F i (zLocalStar i))) := by
      have hs : ∑ i : Fin n, ‖gradient (F i) (z i)‖ ^ 2 ≤
          ∑ i : Fin n, 2 * L * (F i (z i) - F i (zLocalStar i)) :=
        sum_le_sum fun i _ ↦ norm_gradient_sq_le_two_mul_sub (hF_smooth i) (hzLocalStar i) (z i)
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg n))) (sq_nonneg η)
      refine hm.trans_eq ?_
      simp only [← mul_sum]
      ring
    have hC := heterogeneity_term_le hL hμ hF_smooth hF_conv hzStar hzLocalStar z hη0 hηL
    have htwo : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - fedDecAvg n z‖ ^ 2 +
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - fedDecAvg n z‖ ^ 2 =
        (2 / (n : ℝ)) * ∑ i : Fin n, ‖z i - fedDecAvg n z‖ ^ 2 := by ring
    change ‖fedDecAvg n z - zStar - η • gbar‖ ^ 2 ≤ _
    rw [hexp]
    linarith

end OptimizationProgress

/-! ### Section 2: Deterministic Consensus Contraction and Drift Recurrence -/

section ConsensusContraction

private lemma ofLp_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (c : Fin d) :
    (∑ j ∈ s, f j).ofLp c = ∑ j ∈ s, (f j).ofLp c := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih]
    rfl

/-- Coordinatewise Gram quadratic-form identity for symmetric doubly-stochastic neighbor mixing
(`8_A2_proofs.tex:101-106`):
`∑ i, ‖fedDecMix W xHalf i - fedDecAvg n (fedDecMix W xHalf)‖ ^ 2 = ∑ c, y_c ⬝ᵥ ((W * Wᵀ) *ᵥ y_c)`
where `y_c j = (xHalf j).ofLp c - (fedDecAvg n xHalf).ofLp c`. -/
theorem sum_norm_fedDecMix_sub_avg_sq_eq {d n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW_symm : W.IsSymm) (hW_ds : W ∈ doublyStochastic ℝ (Fin n))
    (xHalf : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, ‖fedDecMix W xHalf i - fedDecAvg n (fedDecMix W xHalf)‖ ^ 2 =
      ∑ c : Fin d,
        (let y : Fin n → ℝ := fun j ↦ (xHalf j).ofLp c - (fedDecAvg n xHalf).ofLp c
         y ⬝ᵥ ((W * Wᵀ) *ᵥ y)) := by
  let xbar := fedDecAvg n xHalf
  rw [fedDecAvg_fedDecMix hW_ds xHalf]
  have hmix_sub : ∀ i : Fin n,
      fedDecMix W xHalf i - xbar = ∑ j : Fin n, W i j • (xHalf j - xbar) := fun i ↦ by
    have hrow : xbar = ∑ j : Fin n, W i j • xbar := by
      rw [← sum_smul, sum_row_of_mem_doublyStochastic hW_ds i, one_smul]
    calc fedDecMix W xHalf i - xbar
        = (∑ j : Fin n, W i j • xHalf j) - (∑ j : Fin n, W i j • xbar) := by
          rw [fedDecMix_def, ← hrow]
      _ = ∑ j : Fin n, W i j • (xHalf j - xbar) := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun j _ ↦ (smul_sub (W i j) (xHalf j) xbar).symm
  have hnorm : ∀ i : Fin n, ‖fedDecMix W xHalf i - xbar‖ ^ 2 =
      ∑ c : Fin d, (∑ j : Fin n, W i j * ((xHalf j).ofLp c - xbar.ofLp c)) ^ 2 := fun i ↦ by
    rw [hmix_sub i, PiLp.norm_sq_eq_of_L2]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, ofLp_sum]
    rfl
  refine (sum_congr rfl fun i _ ↦ hnorm i).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ ↦ ?_
  let y : Fin n → ℝ := fun j ↦ (xHalf j).ofLp c - xbar.ofLp c
  change ∑ i : Fin n, ((W *ᵥ y) i) ^ 2 = y ⬝ᵥ ((W * Wᵀ) *ᵥ y)
  have hdot : ∑ i : Fin n, ((W *ᵥ y) i) ^ 2 = (W *ᵥ y) ⬝ᵥ (W *ᵥ y) := by
    rw [dotProduct]
    exact sum_congr rfl fun i _ ↦ sq ((W *ᵥ y) i)
  rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
  have hWtW : Wᵀ * W = W * Wᵀ := by rw [hW_symm.eq]
  rw [hWtW, dotProduct_comm]

/-- Coordinatewise spectral-gap Rayleigh bound (`8_A2_proofs.tex:106-109`): for a symmetric matrix
`M` satisfying `1 ᵥ* M = 1`, summing the centered quadratic forms across coordinates `c : Fin d`
gives `≤ M.secondEigenvalueAbs * ∑ j, ‖xHalf j - fedDecAvg n xHalf‖ ^ 2`. -/
theorem sum_coord_quad_le_secondEigenvalueAbs {d n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM_symm : M.IsSymm) (hM_one : (1 : Fin n → ℝ) ᵥ* M = 1)
    (xHalf : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ c : Fin d,
        (let y : Fin n → ℝ := fun j ↦ (xHalf j).ofLp c - (fedDecAvg n xHalf).ofLp c
         y ⬝ᵥ (M *ᵥ y)) ≤
      M.secondEigenvalueAbs * ∑ j : Fin n, ‖xHalf j - fedDecAvg n xHalf‖ ^ 2 := by
  have hcoord : ∀ c : Fin d,
      (let y : Fin n → ℝ := fun j ↦ (xHalf j).ofLp c - (fedDecAvg n xHalf).ofLp c
       y ⬝ᵥ (M *ᵥ y)) ≤
        M.secondEigenvalueAbs *
          ∑ j : Fin n, ((xHalf j).ofLp c - (fedDecAvg n xHalf).ofLp c) ^ 2 := fun c ↦ by
    have havg_c : (fedDecAvg n xHalf).ofLp c = (n : ℝ)⁻¹ * ∑ k : Fin n, (xHalf k).ofLp c := by
      rw [fedDecAvg_def]
      exact congrArg ((n : ℝ)⁻¹ * ·) (ofLp_sum univ xHalf c)
    have hray := fact_symm_quadratic_le_secondEigenvalueAbs hM_symm hM_one
      (fun j ↦ (xHalf j).ofLp c)
    simpa only [havg_c] using hray
  refine (sum_le_sum fun c _ ↦ hcoord c).trans_eq ?_
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

/-- Half-step Young and centering contraction (`8_A2_proofs.tex:110-120`): for `0 ≤ lam2 < 1` and
`fedDecAlpha lam2 = lam2 / (1 - lam2)`, multiplying the sum of squared half-step consensus errors
by `lam2` yields at most `∑ j, ‖z j - fedDecAvg n z‖ ^ 2` plus
`fedDecAlpha lam2 * (η s) ^ 2 * ∑ j, ‖gradEst j (z j) (ξs j)‖ ^ 2`. -/
theorem lam2_mul_sum_norm_fedDecXHalf_sub_avg_sq_le {d n : ℕ} [NeZero n] {Ξ : Type*}
    {lam2 : ℝ} (hlam0 : 0 ≤ lam2) (hlam1 : lam2 < 1)
    (gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d)) (s : ℕ) (ξs : Fin n → Ξ) :
    lam2 * ∑ j : Fin n,
        ‖fedDecXHalf gradEst η z s j (ξs j) -
          fedDecAvg n (fun k ↦ fedDecXHalf gradEst η z s k (ξs k))‖ ^ 2 ≤
      ∑ j : Fin n, ‖z j - fedDecAvg n z‖ ^ 2 +
        fedDecAlpha lam2 * (η s) ^ 2 * ∑ j : Fin n, ‖gradEst j (z j) (ξs j)‖ ^ 2 := by
  rcases hlam0.eq_or_lt with rfl | hlam_pos
  · rw [zero_mul, fedDecAlpha_def, zero_div, zero_mul, zero_mul, add_zero]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  · let α := fedDecAlpha lam2
    have h1_sub : 0 < 1 - lam2 := sub_pos.mpr hlam1
    have hα_pos : 0 < α := by
      rw [show α = lam2 / (1 - lam2) from fedDecAlpha_def lam2]
      exact div_pos hlam_pos h1_sub
    have hcoeff1 : lam2 * (1 + α⁻¹) = 1 := by
      dsimp only [α]
      rw [fedDecAlpha_def]
      field_simp [hlam_pos.ne', h1_sub.ne']
      ring
    have hcoeff2 : lam2 * (1 + α) = α := by
      dsimp only [α]
      rw [fedDecAlpha_def]
      field_simp [h1_sub.ne']
      ring
    let g : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦ gradEst j (z j) (ξs j)
    have havg_xhalf : fedDecAvg n (fun k ↦ fedDecXHalf gradEst η z s k (ξs k)) =
        fedDecAvg n z - η s • fedDecAvg n g := by
      simp only [fedDecAvg_def, fedDecXHalf_def, g]
      rw [sum_sub_distrib, smul_sub, ← smul_sum, smul_comm]
    have hdiff : ∀ j : Fin n,
        fedDecXHalf gradEst η z s j (ξs j) -
            fedDecAvg n (fun k ↦ fedDecXHalf gradEst η z s k (ξs k)) =
          (z j - fedDecAvg n z) + (-(η s • (g j - fedDecAvg n g))) := fun j ↦ by
      rw [havg_xhalf, fedDecXHalf_def, smul_sub]
      abel
    have hyoung : ∀ j : Fin n,
        ‖fedDecXHalf gradEst η z s j (ξs j) -
            fedDecAvg n (fun k ↦ fedDecXHalf gradEst η z s k (ξs k))‖ ^ 2 ≤
          (1 + α⁻¹) * ‖z j - fedDecAvg n z‖ ^ 2 +
            (1 + α) * (η s) ^ 2 * ‖g j - fedDecAvg n g‖ ^ 2 := fun j ↦ by
      rw [hdiff j]
      refine (fact_add_norm_sq_le (z j - fedDecAvg n z) (-(η s • (g j - fedDecAvg n g)))
        hα_pos).trans_eq ?_
      rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hsum_young : ∑ j : Fin n,
        ‖fedDecXHalf gradEst η z s j (ξs j) -
            fedDecAvg n (fun k ↦ fedDecXHalf gradEst η z s k (ξs k))‖ ^ 2 ≤
        (1 + α⁻¹) * ∑ j : Fin n, ‖z j - fedDecAvg n z‖ ^ 2 +
          (1 + α) * (η s) ^ 2 * ∑ j : Fin n, ‖g j‖ ^ 2 := by
      have hs : ∑ j : Fin n,
          ‖fedDecXHalf gradEst η z s j (ξs j) -
              fedDecAvg n (fun k ↦ fedDecXHalf gradEst η z s k (ξs k))‖ ^ 2 ≤
          (1 + α⁻¹) * ∑ j : Fin n, ‖z j - fedDecAvg n z‖ ^ 2 +
            (1 + α) * (η s) ^ 2 * ∑ j : Fin n, ‖g j - fedDecAvg n g‖ ^ 2 := by
        refine (sum_le_sum fun j _ ↦ hyoung j).trans_eq ?_
        simp only [sum_add_distrib, ← mul_sum]
      have hcenter : ∑ j : Fin n, ‖g j - fedDecAvg n g‖ ^ 2 ≤ ∑ j : Fin n, ‖g j‖ ^ 2 := by
        simpa only [fedDecAvg_def] using sum_norm_sub_avg_sq_le g
      have hcenter_mul : (1 + α) * (η s) ^ 2 * ∑ j : Fin n, ‖g j - fedDecAvg n g‖ ^ 2 ≤
          (1 + α) * (η s) ^ 2 * ∑ j : Fin n, ‖g j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hcenter (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_young hlam_pos.le
    calc lam2 * ∑ j : Fin n,
            ‖fedDecXHalf gradEst η z s j (ξs j) -
              fedDecAvg n (fun k ↦ fedDecXHalf gradEst η z s k (ξs k))‖ ^ 2
        ≤ lam2 * ((1 + α⁻¹) * ∑ j : Fin n, ‖z j - fedDecAvg n z‖ ^ 2 +
            (1 + α) * (η s) ^ 2 * ∑ j : Fin n, ‖g j‖ ^ 2) := hmul
      _ = (lam2 * (1 + α⁻¹)) * ∑ j : Fin n, ‖z j - fedDecAvg n z‖ ^ 2 +
            (lam2 * (1 + α)) * (η s) ^ 2 * ∑ j : Fin n, ‖g j‖ ^ 2 := by ring
      _ = ∑ j : Fin n, ‖z j - fedDecAvg n z‖ ^ 2 +
            α * (η s) ^ 2 * ∑ j : Fin n, ‖g j‖ ^ 2 := by rw [hcoeff1, hcoeff2, one_mul]

private lemma drift_unroll_Z {H n : ℕ} {α G : ℝ} (hα : 0 ≤ α) {η DZ DX : ℕ → ℝ}
    (hη_nonneg : ∀ s, 1 ≤ s → 0 ≤ η s)
    (hη_anti : ∀ ⦃s₁ s₂⦄, 1 ≤ s₁ → s₁ ≤ s₂ → η s₂ ≤ η s₁)
    (hDZ_not_dvd : ∀ t, 2 ≤ t → ¬ H ∣ t → DZ t = DX t)
    (hstep : ∀ s, 1 ≤ s → DX (s + 1) ≤ DZ s + α * (η s) ^ 2 * (n : ℝ) * G ^ 2)
    {tb : ℕ} (htb : 1 ≤ tb) (hDZ_tb : DZ tb = 0) :
    ∀ k : ℕ, (∀ j : ℕ, 1 ≤ j → j ≤ k → ¬ H ∣ (tb + j)) →
      DZ (tb + k) ≤ (k : ℝ) * (η tb) ^ 2 * (α * (n : ℝ) * G ^ 2) := by
  have hC : 0 ≤ α * (n : ℝ) * G ^ 2 := by positivity
  intro k
  induction k with
  | zero =>
    intro _
    simp [hDZ_tb]
  | succ k ih =>
    intro hnodvd
    have hih : DZ (tb + k) ≤ (k : ℝ) * (η tb) ^ 2 * (α * (n : ℝ) * G ^ 2) :=
      ih fun j hj1 hjk ↦ hnodvd j hj1 (by omega)
    have hnot : ¬ H ∣ (tb + (k + 1)) := hnodvd (k + 1) (by omega) le_rfl
    have heq : DZ (tb + (k + 1)) = DX ((tb + k) + 1) := by
      rw [show tb + (k + 1) = (tb + k) + 1 by omega]
      exact hDZ_not_dvd ((tb + k) + 1) (by omega)
        (by rwa [show (tb + k) + 1 = tb + (k + 1) by omega])
    have hst := hstep (tb + k) (by omega)
    have hη_le : η (tb + k) ≤ η tb := hη_anti htb (by omega)
    have hη_nn : 0 ≤ η (tb + k) := hη_nonneg (tb + k) (by omega)
    have hsq_le : (η (tb + k)) ^ 2 ≤ (η tb) ^ 2 :=
      pow_le_pow_left₀ hη_nn hη_le 2
    have hterm_le : α * (η (tb + k)) ^ 2 * (n : ℝ) * G ^ 2 ≤
        (η tb) ^ 2 * (α * (n : ℝ) * G ^ 2) := by
      calc α * (η (tb + k)) ^ 2 * (n : ℝ) * G ^ 2
          = (η (tb + k)) ^ 2 * (α * (n : ℝ) * G ^ 2) := by ring
        _ ≤ (η tb) ^ 2 * (α * (n : ℝ) * G ^ 2) := mul_le_mul_of_nonneg_right hsq_le hC
    rw [heq]
    push_cast
    linarith

private lemma drift_unroll_X {H n : ℕ} {α G : ℝ} (hα : 0 ≤ α) {η DZ DX : ℕ → ℝ}
    (hη_nonneg : ∀ s, 1 ≤ s → 0 ≤ η s)
    (hη_anti : ∀ ⦃s₁ s₂⦄, 1 ≤ s₁ → s₁ ≤ s₂ → η s₂ ≤ η s₁)
    (hDZ_not_dvd : ∀ t, 2 ≤ t → ¬ H ∣ t → DZ t = DX t)
    (hstep : ∀ s, 1 ≤ s → DX (s + 1) ≤ DZ s + α * (η s) ^ 2 * (n : ℝ) * G ^ 2)
    {tb k : ℕ} (htb : 1 ≤ tb) (hDZ_tb : DZ tb = 0) (hk : 1 ≤ k)
    (hnodvd : ∀ j : ℕ, 1 ≤ j → j < k → ¬ H ∣ (tb + j)) :
    DX (tb + k) ≤ (k : ℝ) * (η tb) ^ 2 * (α * (n : ℝ) * G ^ 2) := by
  have hC : 0 ≤ α * (n : ℝ) * G ^ 2 := by positivity
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hZ := drift_unroll_Z hα hη_nonneg hη_anti hDZ_not_dvd hstep htb hDZ_tb m
    (fun j hj1 hjm ↦ hnodvd j hj1 (by omega))
  have hst := hstep (tb + m) (by omega)
  have hη_le : η (tb + m) ≤ η tb := hη_anti htb (by omega)
  have hη_nn : 0 ≤ η (tb + m) := hη_nonneg (tb + m) (by omega)
  have hsq_le : (η (tb + m)) ^ 2 ≤ (η tb) ^ 2 := pow_le_pow_left₀ hη_nn hη_le 2
  have hterm_le : α * (η (tb + m)) ^ 2 * (n : ℝ) * G ^ 2 ≤
      (η tb) ^ 2 * (α * (n : ℝ) * G ^ 2) := by
    calc α * (η (tb + m)) ^ 2 * (n : ℝ) * G ^ 2
        = (η (tb + m)) ^ 2 * (α * (n : ℝ) * G ^ 2) := by ring
      _ ≤ (η tb) ^ 2 * (α * (n : ℝ) * G ^ 2) := mul_le_mul_of_nonneg_right hsq_le hC
  rw [show tb + (m + 1) = (tb + m) + 1 by omega]
  push_cast
  linarith

private lemma stepsize_nonneg_of_anti_step {H : ℕ} {η : ℕ → ℝ}
    (hη_anti : ∀ ⦃s₁ s₂⦄, 1 ≤ s₁ → s₁ ≤ s₂ → η s₂ ≤ η s₁)
    (hη_step : ∀ s, 1 ≤ s → η s ≤ 2 * η (s + H)) :
    ∀ s, 1 ≤ s → 0 ≤ η s := fun s hs ↦ by
  have h1 : η s ≤ 2 * η (s + H) := hη_step s hs
  have h2 : η (s + H) ≤ η s := hη_anti hs (Nat.le_add_right s H)
  linarith

private lemma stepsize_sq_tb_le {H : ℕ} {η : ℕ → ℝ}
    (hη_anti : ∀ ⦃s₁ s₂⦄, 1 ≤ s₁ → s₁ ≤ s₂ → η s₂ ≤ η s₁)
    (hη_step : ∀ s, 1 ≤ s → η s ≤ 2 * η (s + H))
    {tb t : ℕ} (htb : 1 ≤ tb) (ht : 1 ≤ t) (hle : t ≤ tb + H) :
    (η tb) ^ 2 ≤ 4 * (η t) ^ 2 := by
  have hη_nn := stepsize_nonneg_of_anti_step hη_anti hη_step tb htb
  have h1 : η tb ≤ 2 * η (tb + H) := hη_step tb htb
  have h2 : η (tb + H) ≤ η t := hη_anti ht hle
  have hle2 : η tb ≤ 2 * η t := by linarith
  have hsq := pow_le_pow_left₀ hη_nn hle2 2
  linarith [show (2 * η t) ^ 2 = 4 * (η t) ^ 2 by ring]

/-- Consensus drift recurrence for the post-broadcast iterate sequence `DZ`
(`8_A2_proofs.tex:125-150`): under periodic resets `DZ t = 0` at `t = 1` and at multiples `H ∣ t`
(`2 ≤ t`), `DZ t = DX t` otherwise, and one-step growth
`DX (s + 1) ≤ DZ s + α * (η s) ^ 2 * n * G ^ 2` with antitone stepsize `η s ≤ 2 * η (s + H)`,
every `t ≥ 1` satisfies `DZ t ≤ (η t) ^ 2 * 4 * α * H * n * G ^ 2`. -/
theorem consensus_drift_recurrence_Z {H n : ℕ} (hH : 1 ≤ H) {α G : ℝ} (hα : 0 ≤ α)
    {η DZ DX : ℕ → ℝ}
    (hη_anti : ∀ ⦃s₁ s₂⦄, 1 ≤ s₁ → s₁ ≤ s₂ → η s₂ ≤ η s₁)
    (hη_step : ∀ s, 1 ≤ s → η s ≤ 2 * η (s + H))
    (hDZ1 : DZ 1 = 0)
    (hDZ_dvd : ∀ t, 2 ≤ t → H ∣ t → DZ t = 0)
    (hDZ_not_dvd : ∀ t, 2 ≤ t → ¬ H ∣ t → DZ t = DX t)
    (hstep : ∀ s, 1 ≤ s → DX (s + 1) ≤ DZ s + α * (η s) ^ 2 * (n : ℝ) * G ^ 2) :
    ∀ t, 1 ≤ t → DZ t ≤ (η t) ^ 2 * 4 * α * (H : ℝ) * (n : ℝ) * G ^ 2 := by
  have hη_nonneg := stepsize_nonneg_of_anti_step hη_anti hη_step
  have hC : 0 ≤ α * (n : ℝ) * G ^ 2 := by positivity
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [hDZ1]
    positivity
  · by_cases hdvd : H ∣ t
    · rw [hDZ_dvd t ht2 hdvd]
      positivity
    · rcases lt_or_ge t H with htH | hHt
      · let k : ℕ := t - 1
        have htk : 1 + k = t := by omega
        have hnodvd : ∀ j : ℕ, 1 ≤ j → j ≤ k → ¬ H ∣ (1 + j) := fun j hj1 hjk hd ↦ by
          have hle := Nat.le_of_dvd (by omega : 0 < 1 + j) hd
          omega
        have hunroll := drift_unroll_Z hα hη_nonneg hη_anti hDZ_not_dvd hstep le_rfl hDZ1 k hnodvd
        rw [htk] at hunroll
        have hkH : (k : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : k ≤ H)
        have hη_sq := stepsize_sq_tb_le hη_anti hη_step le_rfl ht (by omega : t ≤ 1 + H)
        have h1 : (k : ℝ) * (η 1) ^ 2 ≤ (H : ℝ) * (4 * (η t) ^ 2) :=
          mul_le_mul hkH hη_sq (sq_nonneg _) (Nat.cast_nonneg H)
        have h2 := mul_le_mul_of_nonneg_right h1 hC
        linarith [hunroll, show (H : ℝ) * (4 * (η t) ^ 2) * (α * (n : ℝ) * G ^ 2) =
          (η t) ^ 2 * 4 * α * (H : ℝ) * (n : ℝ) * G ^ 2 by ring]
      · have hH2 : 2 ≤ H := by
          by_contra hlt
          have hH1 : H = 1 := by omega
          exact hdvd (hH1 ▸ one_dvd t)
        let q : ℕ := t / H
        let k : ℕ := t % H
        let tb : ℕ := q * H
        have hq1 : 1 ≤ q := Nat.div_pos hHt (by omega : 0 < H)
        have htb2 : 2 ≤ tb := by
          calc 2 ≤ 1 * H := by omega
            _ ≤ q * H := Nat.mul_le_mul_right H hq1
        have htb_eq : tb + k = t := by
          dsimp only [tb, q, k]
          rw [mul_comm]
          exact Nat.div_add_mod t H
        have hk_lt : k < H := Nat.mod_lt t (by omega : 0 < H)
        have hDZ_tb : DZ tb = 0 := hDZ_dvd tb htb2 (dvd_mul_left H q)
        have hnodvd : ∀ j : ℕ, 1 ≤ j → j ≤ k → ¬ H ∣ (tb + j) := fun j hj1 hjk hd ↦ by
          have hmod : (tb + j) % H = 0 := Nat.mod_eq_zero_of_dvd hd
          have hmod2 : (tb + j) % H = j := by
            dsimp only [tb]
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : j < H)]
          omega
        have hunroll := drift_unroll_Z hα hη_nonneg hη_anti hDZ_not_dvd hstep
          (by omega : 1 ≤ tb) hDZ_tb k hnodvd
        rw [htb_eq] at hunroll
        have hkH : (k : ℝ) ≤ (H : ℝ) := by exact_mod_cast hk_lt.le
        have hη_sq := stepsize_sq_tb_le hη_anti hη_step
          (by omega : 1 ≤ tb) ht (by omega : t ≤ tb + H)
        have h1 : (k : ℝ) * (η tb) ^ 2 ≤ (H : ℝ) * (4 * (η t) ^ 2) :=
          mul_le_mul hkH hη_sq (sq_nonneg _) (Nat.cast_nonneg H)
        have h2 := mul_le_mul_of_nonneg_right h1 hC
        linarith [hunroll, show (H : ℝ) * (4 * (η t) ^ 2) * (α * (n : ℝ) * G ^ 2) =
          (η t) ^ 2 * 4 * α * (H : ℝ) * (n : ℝ) * G ^ 2 by ring]

/-- Consensus drift recurrence for the pre-broadcast mixed iterate sequence `DX` at server
synchronization rounds `H ∣ t` (`2 ≤ t`, `8_A2_proofs.tex:150, 164`):
`DX t ≤ (η t) ^ 2 * 4 * α * H * n * G ^ 2`. -/
theorem consensus_drift_recurrence_X {H n : ℕ} (hH : 1 ≤ H) {α G : ℝ} (hα : 0 ≤ α)
    {η DZ DX : ℕ → ℝ}
    (hη_anti : ∀ ⦃s₁ s₂⦄, 1 ≤ s₁ → s₁ ≤ s₂ → η s₂ ≤ η s₁)
    (hη_step : ∀ s, 1 ≤ s → η s ≤ 2 * η (s + H))
    (hDZ1 : DZ 1 = 0)
    (hDZ_dvd : ∀ t, 2 ≤ t → H ∣ t → DZ t = 0)
    (hDZ_not_dvd : ∀ t, 2 ≤ t → ¬ H ∣ t → DZ t = DX t)
    (hstep : ∀ s, 1 ≤ s → DX (s + 1) ≤ DZ s + α * (η s) ^ 2 * (n : ℝ) * G ^ 2) :
    ∀ t, 2 ≤ t → H ∣ t → DX t ≤ (η t) ^ 2 * 4 * α * (H : ℝ) * (n : ℝ) * G ^ 2 := by
  have hη_nonneg := stepsize_nonneg_of_anti_step hη_anti hη_step
  have hC : 0 ≤ α * (n : ℝ) * G ^ 2 := by positivity
  intro t ht2 hdvd
  rcases eq_or_lt_of_le hH with hH1 | hH2
  · subst hH1
    let s : ℕ := t - 1
    have hts : s + 1 = t := by omega
    have hs1 : 1 ≤ s := by omega
    have hDZ_s : DZ s = 0 := by
      rcases eq_or_lt_of_le hs1 with hs_eq | hs2
      · rw [← hs_eq]
        exact hDZ1
      · exact hDZ_dvd s hs2 (one_dvd s)
    have hst := hstep s hs1
    rw [hts, hDZ_s, zero_add] at hst
    have hη_sq := stepsize_sq_tb_le hη_anti hη_step hs1 (by omega : 1 ≤ t)
      (by omega : t ≤ s + 1)
    have hmul := mul_le_mul_of_nonneg_right hη_sq hC
    push_cast
    linarith [hst, show 4 * (η t) ^ 2 * (α * (n : ℝ) * G ^ 2) =
      (η t) ^ 2 * 4 * α * 1 * (n : ℝ) * G ^ 2 by ring]
  · rcases hdvd with ⟨q, rfl⟩
    have hq1 : 1 ≤ q := by
      by_contra hq0
      have : q = 0 := by omega
      subst this
      omega
    rcases eq_or_lt_of_le hq1 with rfl | hq2
    · rw [mul_one] at ht2 ⊢
      let k : ℕ := H - 1
      have hHk : 1 + k = H := by omega
      have hnodvd : ∀ j : ℕ, 1 ≤ j → j < k → ¬ H ∣ (1 + j) := fun j hj1 hjk hd ↦ by
        have hle := Nat.le_of_dvd (by omega : 0 < 1 + j) hd
        omega
      have hunroll := drift_unroll_X hα hη_nonneg hη_anti hDZ_not_dvd hstep le_rfl hDZ1
        (by omega : 1 ≤ k) hnodvd
      rw [hHk] at hunroll
      have hkH : (k : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : k ≤ H)
      have hη_sq := stepsize_sq_tb_le hη_anti hη_step le_rfl (by omega : 1 ≤ H)
        (by omega : H ≤ 1 + H)
      have h1 : (k : ℝ) * (η 1) ^ 2 ≤ (H : ℝ) * (4 * (η H) ^ 2) :=
        mul_le_mul hkH hη_sq (sq_nonneg _) (Nat.cast_nonneg H)
      have h2 := mul_le_mul_of_nonneg_right h1 hC
      linarith [hunroll, show (H : ℝ) * (4 * (η H) ^ 2) * (α * (n : ℝ) * G ^ 2) =
        (η H) ^ 2 * 4 * α * (H : ℝ) * (n : ℝ) * G ^ 2 by ring]
    · let tb : ℕ := H * (q - 1)
      have htb2 : 2 ≤ tb := by
        calc 2 ≤ H * 1 := by omega
          _ ≤ H * (q - 1) := Nat.mul_le_mul_left H (by omega : 1 ≤ q - 1)
      have htb_eq : tb + H = H * q := by
        dsimp only [tb]
        calc H * (q - 1) + H = H * (q - 1 + 1) := by ring
          _ = H * q := by rw [Nat.sub_add_cancel hq1]
      have hDZ_tb : DZ tb = 0 := hDZ_dvd tb htb2 (dvd_mul_right H (q - 1))
      have hnodvd : ∀ j : ℕ, 1 ≤ j → j < H → ¬ H ∣ (tb + j) := fun j hj1 hjH hd ↦ by
        have hmod : (tb + j) % H = 0 := Nat.mod_eq_zero_of_dvd hd
        have hmod2 : (tb + j) % H = j := by
          dsimp only [tb]
          rw [mul_comm H (q - 1), Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjH]
        omega
      have hunroll := drift_unroll_X hα hη_nonneg hη_anti hDZ_not_dvd hstep
        (by omega : 1 ≤ tb) hDZ_tb hH hnodvd
      rw [htb_eq] at hunroll
      have hη_sq := stepsize_sq_tb_le hη_anti hη_step
        (by omega : 1 ≤ tb) (by omega : 1 ≤ H * q) (by omega : H * q ≤ tb + H)
      have h1 : (H : ℝ) * (η tb) ^ 2 ≤ (H : ℝ) * (4 * (η (H * q)) ^ 2) :=
        mul_le_mul_of_nonneg_left hη_sq (Nat.cast_nonneg H)
      have h2 := mul_le_mul_of_nonneg_right h1 hC
      linarith [hunroll, show (H : ℝ) * (4 * (η (H * q)) ^ 2) * (α * (n : ℝ) * G ^ 2) =
        (η (H * q)) ^ 2 * 4 * α * (H : ℝ) * (n : ℝ) * G ^ 2 by ring]

/-- Combined consensus drift recurrence (`8_A2_proofs.tex:125-150, 164`) simultaneously bounding
`DZ t` for all `t ≥ 1` and `DX t` at all broadcast rounds `2 ≤ t` with `H ∣ t` by
`(η t) ^ 2 * 4 * α * H * n * G ^ 2`. -/
theorem consensus_drift_recurrence {H n : ℕ} (hH : 1 ≤ H) {α G : ℝ} (hα : 0 ≤ α)
    {η DZ DX : ℕ → ℝ}
    (hη_anti : ∀ ⦃s₁ s₂⦄, 1 ≤ s₁ → s₁ ≤ s₂ → η s₂ ≤ η s₁)
    (hη_step : ∀ s, 1 ≤ s → η s ≤ 2 * η (s + H))
    (hDZ1 : DZ 1 = 0)
    (hDZ_dvd : ∀ t, 2 ≤ t → H ∣ t → DZ t = 0)
    (hDZ_not_dvd : ∀ t, 2 ≤ t → ¬ H ∣ t → DZ t = DX t)
    (hstep : ∀ s, 1 ≤ s → DX (s + 1) ≤ DZ s + α * (η s) ^ 2 * (n : ℝ) * G ^ 2) :
    (∀ t, 1 ≤ t → DZ t ≤ (η t) ^ 2 * 4 * α * (H : ℝ) * (n : ℝ) * G ^ 2) ∧
      (∀ t, 2 ≤ t → H ∣ t → DX t ≤ (η t) ^ 2 * 4 * α * (H : ℝ) * (n : ℝ) * G ^ 2) :=
  ⟨consensus_drift_recurrence_Z hH hα hη_anti hη_step hDZ1 hDZ_dvd hDZ_not_dvd hstep,
   consensus_drift_recurrence_X hH hα hη_anti hη_step hDZ1 hDZ_dvd hDZ_not_dvd hstep⟩

end ConsensusContraction

end Papers.arxiv_2306_06715
