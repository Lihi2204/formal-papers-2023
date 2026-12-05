/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk A Lorenz, Felix Schneppe, Lionel
   Tondji, "Linearly convergent adjoint free solution of least squares problems by random
   descent", arXiv:2306.01946v2, https://arxiv.org/abs/2306.01946, DOI:
   https://doi.org/10.1088/1361-6420/ad08ed. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_01946/README.md.
-/

public import Papers.arxiv_2306_01946.SGDAS.Algorithm
public import Papers.arxiv_2306_01946.Sampling.DiscreteLaws

import Mathlib.Probability.HasLawExists
import Papers.arxiv_2306_01946.SGDAS.IterateConvergence

/-!
# SGDAS General Residual Convergence and Joint Convergence Witness

Formalization of Section 3.1 residual convergence and joint non-vacuity witness for
`arXiv:2306.01946v2`:

1. **General residual descent**: one-step and full-trajectory
   expected residual descent, plus monotone convergence when `0 < τ k < 2 / (c * ‖A‖²)`.
2. **Sublinear normal-equation rate**: `O(1 / N)` decay of
   `min_{k < N} E[‖Aᵀ (A v^k - b)‖²]` at `v₀ = 0`, `τ = (c * ‖A‖²)⁻¹`.
3. **Linear range convergence**: sharp contraction interval `0 ≤ β < 1` and linear
   decay `β ^ k * ‖A v₀ - b‖²` when `b ∈ rg A`.
4. **Joint witness (`sgdas_joint_convergence_witness`)**: concrete non-diagonal `Fin 3 × Fin 2`
   realization with `rademacherVecMeasure 2`.

## Main declarations

- **Residual convergence**: `integral_sq_residual_sgdasStep_le`,
  `integral_sq_residual_sgdasIter_succ_le`, `antitone_and_tendsto_integral_sq_residual_sgdasIter`,
  `inf'_integral_sq_normal_residual_sgdasIter_le`, `sgdasResidualFactor_mem_Ico`,
  `integral_sq_residual_sgdasStep_le_of_mem_range`,
  `integral_sq_residual_sgdasIter_const_le_of_mem_range`,
  `integral_sq_residual_sgdasIter_opt_le_of_mem_range`.
- **Witness**: `sgdas_joint_convergence_witness`.

## Source correspondence (`ip_article.tex`)

- `\label{thm:rangeconvergence}`: `integral_sq_residual_sgdasStep_le`,
  `integral_sq_residual_sgdasIter_succ_le`, `antitone_and_tendsto_integral_sq_residual_sgdasIter`.
- `\label{thm:sublinear-ls-residual}`: `inf'_integral_sq_normal_residual_sgdasIter_le`.
- `\label{thm:linearconvergenceresidual}`: `sgdasResidualFactor_mem_Ico`,
  `integral_sq_residual_sgdasStep_le_of_mem_range`,
  `integral_sq_residual_sgdasIter_const_le_of_mem_range`.
- `\label{cor:linearconvergenceresidual}`: `integral_sq_residual_sgdasIter_opt_le_of_mem_range`.

## Formalization Notes

- `\label{thm:rangeconvergence}`: `strictly decreasing` fails when `Aᵀ (A v^k - b) = 0`; proved
  non-increasing (`Antitone`) and convergent (`Erratum 6`).
- `\label{thm:linearconvergenceresidual}`, `\label{cor:linearconvergenceresidual}`: omit
  `b ∈ rg A`, and `0 < β` fails at `d = 1, c = 1, σ_min(A) = ‖A‖, τ = 1 / (c ‖A‖²)`; enforced
  `b ∈ LinearMap.range A.toEuclideanLin` and sharp `0 ≤ β < 1` (`Erratum 4`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01946

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

private lemma inner_toEuclideanLin_eq_transpose {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪y, A.toEuclideanLin x⟫_ℝ = ⟪Aᵀ.toEuclideanLin y, x⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma norm_toEuclideanLin_le_l2_opNorm {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  have h := A.l2_opNorm_mulVec x; change ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ at h; exact h

private lemma norm_sub_sq_le_two {E : Type*} [NormedAddCommGroup E] (u w : E) :
    ‖u - w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h2 : (‖u‖ + ‖w‖) ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u‖ - ‖w‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u w) 2).trans h2

private lemma sq_norm_toEuclideanLin_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖A.toEuclideanLin x‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
  calc ‖A.toEuclideanLin x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_l2_opNorm A x) 2
    _ = ‖A‖ ^ 2 * ‖x‖ ^ 2 := by ring

private lemma mul_two_sub_pos_of_mem_Ioo {τ c normA : ℝ} (h0 : 0 < τ)
    (h1 : τ < 2 / (c * normA ^ 2)) : 0 < τ * (2 - τ * c * normA ^ 2) := by
  have hdenom_pos : 0 < c * normA ^ 2 := (div_pos_iff_of_pos_left two_pos).mp (h0.trans h1)
  exact mul_pos h0 (by linarith [(lt_div_iff₀ hdenom_pos).mp h1])

private lemma antitone_and_tendsto_of_descent {f g : ℕ → ℝ} {coeff : ℕ → ℝ}
    (hf_nn : ∀ k, 0 ≤ f k) (hg_nn : ∀ k, 0 ≤ g k) (hcoeff : ∀ k, 0 < coeff k)
    (hstep : ∀ k, f (k + 1) ≤ f k - coeff k * g k) :
    Antitone f ∧ ∃ L : ℝ, 0 ≤ L ∧ Tendsto f atTop (nhds L) := by
  have hant : Antitone f := antitone_nat_of_succ_le fun k ↦ by
    have := hstep k; have := mul_nonneg (hcoeff k).le (hg_nn k); linarith
  exact ⟨hant, tendsto_of_antitone_nonneg hant hf_nn⟩

section ResidualConvergence

private lemma sq_norm_residual_sgdasStep_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (v x : EuclideanSpace ℝ (Fin d)) :
    ‖A.toEuclideanLin (sgdasStep A b τ v x) - b‖ ^ 2 =
      ‖A.toEuclideanLin v - b‖ ^ 2 -
        2 * τ * ⟪A.toEuclideanLin v - b, A.toEuclideanLin x⟫_ℝ ^ 2 +
        τ ^ 2 * (⟪A.toEuclideanLin v - b, A.toEuclideanLin x⟫_ℝ ^ 2 *
          ‖A.toEuclideanLin x‖ ^ 2) := by
  rw [sgdasStep_apply, map_sub, map_smul, sub_right_comm, norm_sub_sq_real, norm_smul,
    Real.norm_eq_abs, real_inner_smul_right, mul_pow, sq_abs]
  ring

private lemma sq_norm_residual_sgdasStep_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (v x : EuclideanSpace ℝ (Fin d)) :
    ‖A.toEuclideanLin (sgdasStep A b τ v x) - b‖ ^ 2 ≤
      ((4 * ‖A‖ ^ 2 + 8 * τ ^ 2 * ‖A‖ ^ 6) * ‖v‖ ^ 2 +
        (2 * ‖b‖ ^ 2 + 8 * τ ^ 2 * ‖A‖ ^ 4 * ‖b‖ ^ 2)) * (‖x‖ ^ 4 + 1) := by
  have h1 := norm_sub_sq_le_two (A.toEuclideanLin (sgdasStep A b τ v x)) b
  have hA_step := sq_norm_toEuclideanLin_le A (sgdasStep A b τ v x)
  have h2 := mul_le_mul_of_nonneg_left (sq_norm_sgdasStep_le A b τ v x) (sq_nonneg ‖A‖)
  have hx1 : 1 ≤ ‖x‖ ^ 4 + 1 := by linarith [pow_nonneg (norm_nonneg x) 4]
  have hb_le : 2 * ‖b‖ ^ 2 ≤ 2 * ‖b‖ ^ 2 * (‖x‖ ^ 4 + 1) := by
    simpa using mul_le_mul_of_nonneg_left hx1 (by positivity : 0 ≤ 2 * ‖b‖ ^ 2)
  calc ‖A.toEuclideanLin (sgdasStep A b τ v x) - b‖ ^ 2
      ≤ 2 * ‖A.toEuclideanLin (sgdasStep A b τ v x)‖ ^ 2 + 2 * ‖b‖ ^ 2 := h1
    _ ≤ 2 * (‖A‖ ^ 2 * (((2 + 4 * τ ^ 2 * ‖A‖ ^ 4) * ‖v‖ ^ 2 +
          4 * τ ^ 2 * ‖A‖ ^ 2 * ‖b‖ ^ 2) * (‖x‖ ^ 4 + 1))) +
          2 * ‖b‖ ^ 2 * (‖x‖ ^ 4 + 1) := by linarith
    _ = ((4 * ‖A‖ ^ 2 + 8 * τ ^ 2 * ‖A‖ ^ 6) * ‖v‖ ^ 2 +
          (2 * ‖b‖ ^ 2 + 8 * τ ^ 2 * ‖A‖ ^ 4 * ‖b‖ ^ 2)) * (‖x‖ ^ 4 + 1) := by ring

/-- One-step expected residual descent for an arbitrary linear system `A v = b` and any stepsize `τ
: ℝ`. -/
theorem integral_sq_residual_sgdasStep_le {m d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {c : ℝ} [IsIsotropicSampling μ c] (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ‖A.toEuclideanLin (sgdasStep A b τ v x) - b‖ ^ 2 ∂μ ≤
      ‖A.toEuclideanLin v - b‖ ^ 2 -
        τ * (2 - τ * c * ‖A‖ ^ 2) * ‖Aᵀ.toEuclideanLin (A.toEuclideanLin v - b)‖ ^ 2 := by
  have hmem := IsIsotropicSampling.memLp_two μ c
  have hiso := IsIsotropicSampling.secondMomentMatrix_id (μ := μ) (c := c)
  set r := A.toEuclideanLin v - b
  have hpt_le (x : EuclideanSpace ℝ (Fin d)) :
      ‖A.toEuclideanLin (sgdasStep A b τ v x) - b‖ ^ 2 ≤
        ‖r‖ ^ 2 - 2 * τ * ⟪r, A.toEuclideanLin x⟫_ℝ ^ 2 +
          τ ^ 2 * ‖A‖ ^ 2 * (⟪r, A.toEuclideanLin x⟫_ℝ ^ 2 * ‖x‖ ^ 2) := by
    rw [sq_norm_residual_sgdasStep_eq A b τ v x]
    linarith [mul_le_mul_of_nonneg_left (sq_norm_toEuclideanLin_le A x)
      (by positivity : 0 ≤ τ ^ 2 * ⟪r, A.toEuclideanLin x⟫_ℝ ^ 2)]
  have hint_lhs : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖A.toEuclideanLin (sgdasStep A b τ v x) - b‖ ^ 2) μ := by
    have hcont : Continuous
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖A.toEuclideanLin (sgdasStep A b τ v x) - b‖ ^ 2) := by
      have hA : Continuous A.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
      exact ((hA.comp ((continuous_sgdasStep A b τ).comp
        (continuous_const.prodMk continuous_id))).sub continuous_const).norm.pow 2
    let C := (4 * ‖A‖ ^ 2 + 8 * τ ^ 2 * ‖A‖ ^ 6) * ‖v‖ ^ 2 +
      (2 * ‖b‖ ^ 2 + 8 * τ ^ 2 * ‖A‖ ^ 4 * ‖b‖ ^ 2)
    refine ((integrable_norm_pow_four_add_one μ c).const_mul C).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_norm_residual_sgdasStep_le A b τ v x
  have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ ‖r‖ ^ 2) μ := integrable_const _
  have h2 : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ 2 * τ * ⟪r, A.toEuclideanLin x⟫_ℝ ^ 2) μ := by
    simp_rw [inner_toEuclideanLin_eq_transpose A r, sq]
    exact (integrable_inner_mul_inner hmem _ _).const_mul _
  have h3 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      τ ^ 2 * ‖A‖ ^ 2 * (⟪r, A.toEuclideanLin x⟫_ℝ ^ 2 * ‖x‖ ^ 2)) μ :=
    (integrable_inner_toEuclideanLin_sq_mul_norm_sq μ c A r).const_mul _
  have h12 : Integrable (fun x ↦ ‖r‖ ^ 2 - 2 * τ * ⟪r, A.toEuclideanLin x⟫_ℝ ^ 2) μ := h1.sub h2
  have h123 : Integrable (fun x ↦ ‖r‖ ^ 2 - 2 * τ * ⟪r, A.toEuclideanLin x⟫_ℝ ^ 2 +
      τ ^ 2 * ‖A‖ ^ 2 * (⟪r, A.toEuclideanLin x⟫_ℝ ^ 2 * ‖x‖ ^ 2)) μ := h12.add h3
  have hmono := integral_mono hint_lhs h123 hpt_le
  rw [integral_add h12 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul,
    integral_inner_toEuclideanLin_sq_eq hmem hiso A r,
    integral_inner_toEuclideanLin_sq_mul_norm_sq μ c A r] at hmono
  have hr_const : ∫ _ : EuclideanSpace ℝ (Fin d), ‖r‖ ^ 2 ∂μ = ‖r‖ ^ 2 := by simp
  rw [hr_const] at hmono; linarith

/-- Full-trajectory expected residual descent over `P` for an arbitrary linear system `A v = b`. -/
theorem integral_sq_residual_sgdasIter_succ_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {c : ℝ} [IsIsotropicSampling μ c]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (τ : ℕ → ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ∫ ω, ‖A.toEuclideanLin (sgdasIter A b τ v₀ X (k + 1) ω) - b‖ ^ 2 ∂P ≤
      ∫ ω, ‖A.toEuclideanLin (sgdasIter A b τ v₀ X k ω) - b‖ ^ 2 ∂P -
        τ k * (2 - τ k * c * ‖A‖ ^ 2) *
          ∫ ω, ‖Aᵀ.toEuclideanLin (A.toEuclideanLin (sgdasIter A b τ v₀ X k ω) - b)‖ ^ 2 ∂P := by
  have h1 := integrable_sq_residual_sgdasIter μ c hind hX A b τ v₀ k
  have h2 := integrable_sq_normal_residual_sgdasIter μ c hind hX A b τ v₀ k
  have hcont : Continuous
      (Function.uncurry fun v x ↦ ‖A.toEuclideanLin (sgdasStep A b (τ k) v x) - b‖ ^ 2) :=
    (((LinearMap.continuous_of_finiteDimensional A.toEuclideanLin).comp
      (continuous_sgdasStep A b (τ k))).sub continuous_const).norm.pow 2
  have hψ : Integrable (fun ω ↦ ‖A.toEuclideanLin (sgdasIter A b τ v₀ X k ω) - b‖ ^ 2 -
      τ k * (2 - τ k * c * ‖A‖ ^ 2) *
        ‖Aᵀ.toEuclideanLin (A.toEuclideanLin (sgdasIter A b τ v₀ X k ω) - b)‖ ^ 2) P :=
    h1.sub (h2.const_mul _)
  have hmono := integral_sgdasIter_succ_mono μ c hind hX A b τ v₀ k hcont
    (fun v x ↦ ⟨sq_nonneg _, sq_norm_residual_sgdasStep_le A b (τ k) v x⟩)
    hψ (fun v ↦ integral_sq_residual_sgdasStep_le μ A b (τ k) v)
  simp_rw [sgdasIter_succ]
  rw [integral_sub h1 (h2.const_mul _), integral_const_mul] at hmono
  exact hmono

/-- Monotone non-increasing and convergent residual expectations when `0 < τ k < 2 / (c * ‖A‖ ^ 2)`
for all `k`. -/
theorem antitone_and_tendsto_integral_sq_residual_sgdasIter {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    [IsIsotropicSampling μ c] {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {τ : ℕ → ℝ}
    (hτ : ∀ k, 0 < τ k ∧ τ k < 2 / (c * ‖A‖ ^ 2)) (v₀ : EuclideanSpace ℝ (Fin d)) :
    Antitone (fun k ↦ ∫ ω, ‖A.toEuclideanLin (sgdasIter A b τ v₀ X k ω) - b‖ ^ 2 ∂P) ∧
      ∃ L : ℝ, 0 ≤ L ∧
        Tendsto (fun k ↦ ∫ ω, ‖A.toEuclideanLin (sgdasIter A b τ v₀ X k ω) - b‖ ^ 2 ∂P)
          atTop (nhds L) :=
  antitone_and_tendsto_of_descent
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun k ↦ mul_two_sub_pos_of_mem_Ioo (hτ k).1 (hτ k).2)
    (fun k ↦ integral_sq_residual_sgdasIter_succ_le (c := c) hind hX A b τ v₀ k)

/-- Sublinear `O(1 / N)` convergence of the normal-equation residual: starting at `v₀ = 0` with
constant stepsize `τ = (c * ‖A‖ ^ 2)⁻¹`, `min_{0 ≤ k < N} E[‖Aᵀ (A v^k - b)‖²] ≤ c * ‖A‖² * ‖b‖²
/ N`. -/
theorem inf'_integral_sq_normal_residual_sgdasIter_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    [IsIsotropicSampling μ c] {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) {A : Matrix (Fin m) (Fin d) ℝ} (hA : A ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) {N : ℕ} (hN : 1 ≤ N) :
    let τ := (c * ‖A‖ ^ 2)⁻¹
    (Finset.range N).inf' (Finset.nonempty_range_iff.mpr (by omega))
        (fun k ↦ ∫ ω, ‖Aᵀ.toEuclideanLin
          (A.toEuclideanLin (sgdasIter A b (fun _ ↦ τ) 0 X k ω) - b)‖ ^ 2 ∂P) ≤
        c * ‖A‖ ^ 2 * ‖b‖ ^ 2 / N ∧
      ∃ k < N, ∫ ω, ‖Aᵀ.toEuclideanLin
        (A.toEuclideanLin (sgdasIter A b (fun _ ↦ τ) 0 X k ω) - b)‖ ^ 2 ∂P ≤
          c * ‖A‖ ^ 2 * ‖b‖ ^ 2 / N := by
  dsimp only
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set τ := (c * ‖A‖ ^ 2)⁻¹
  have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hd : d ≠ 0 := fun hd0 ↦ by subst hd0; exact hA (by ext i j; exact Fin.elim0 j)
  have : NeZero d := ⟨hd⟩
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (one_le_constant μ c)
  have hC_pos : 0 < c * ‖A‖ ^ 2 := mul_pos hc_pos (sq_pos_of_pos hnorm_pos)
  have hcoeff : τ * (2 - τ * c * ‖A‖ ^ 2) = (c * ‖A‖ ^ 2)⁻¹ := by
    simp only [τ]; rw [mul_inv]; field_simp [hc_pos.ne', hnorm_pos.ne']; ring
  set bseq : ℕ → ℝ :=
    fun k ↦ ∫ ω, ‖A.toEuclideanLin (sgdasIter A b (fun _ ↦ τ) 0 X k ω) - b‖ ^ 2 ∂P
  set aseq : ℕ → ℝ := fun k ↦ ∫ ω, ‖Aᵀ.toEuclideanLin
    (A.toEuclideanLin (sgdasIter A b (fun _ ↦ τ) 0 X k ω) - b)‖ ^ 2 ∂P
  have htele : ∀ k, aseq k ≤ (c * ‖A‖ ^ 2) * (bseq k - bseq (k + 1)) := fun k ↦ by
    have hstep := integral_sq_residual_sgdasIter_succ_le (c := c) hind hX A b (fun _ ↦ τ) 0 k
    change bseq (k + 1) ≤ bseq k - τ * (2 - τ * c * ‖A‖ ^ 2) * aseq k at hstep
    rw [hcoeff] at hstep
    have hdiv : (c * ‖A‖ ^ 2)⁻¹ * aseq k ≤ bseq k - bseq (k + 1) := by linarith
    calc aseq k = (c * ‖A‖ ^ 2) * ((c * ‖A‖ ^ 2)⁻¹ * aseq k) := by field_simp [hC_pos.ne']
      _ ≤ (c * ‖A‖ ^ 2) * (bseq k - bseq (k + 1)) := mul_le_mul_of_nonneg_left hdiv hC_pos.le
  have hb0 : bseq 0 = ‖b‖ ^ 2 := by simp [bseq, sgdasIter_zero]
  have hres := inf'_range_le_of_telescoping hN hC_pos.le
    (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) htele
  rw [show ∫ ω, ‖A.toEuclideanLin (sgdasIter A b (fun _ ↦ τ) 0 X 0 ω) - b‖ ^ 2 ∂P = bseq 0
    from rfl, hb0, mul_assoc] at hres
  refine ⟨by rw [mul_assoc]; exact hres.1, ?_⟩
  obtain ⟨k, hk, hle⟩ := hres.2
  exact ⟨k, hk, by rw [mul_assoc]; exact hle⟩

private lemma neZero_and_pos_of_stepsize_mem_Ioo {m d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {c : ℝ} [IsIsotropicSampling μ c]
    {A : Matrix (Fin m) (Fin d) ℝ} {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 2 / (c * ‖A‖ ^ 2)) :
    NeZero d ∧ A ≠ 0 ∧ 1 ≤ c ∧ 0 < 2 - τ * c * ‖A‖ ^ 2 := by
  have hdenom_pos : 0 < c * ‖A‖ ^ 2 := (div_pos_iff_of_pos_left two_pos).mp (hτ0.trans hτ1)
  have hA_ne : A ≠ 0 := fun h0 ↦ by simp [h0] at hdenom_pos
  have hd : d ≠ 0 := fun hd0 ↦ by subst hd0; exact hA_ne (by ext i j; exact Fin.elim0 j)
  have hNd : NeZero d := ⟨hd⟩
  exact ⟨hNd, hA_ne, one_le_constant μ c, by linarith [(lt_div_iff₀ hdenom_pos).mp hτ1]⟩

/-- Sharp contraction interval `0 ≤ β < 1` for `β = 1 - τ * A.minPosSingularValue ^ 2 * (2 - τ * c *
‖A‖ ^ 2)`. -/
theorem sgdasResidualFactor_mem_Ico {m d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) {c : ℝ}
    [IsIsotropicSampling μ c] (A : Matrix (Fin m) (Fin d) ℝ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 2 / (c * ‖A‖ ^ 2)) :
    let β := 1 - τ * A.minPosSingularValue ^ 2 * (2 - τ * c * ‖A‖ ^ 2)
    0 ≤ β ∧ β < 1 := by
  dsimp only
  obtain ⟨_, hA_ne, hc1, h2⟩ := neZero_and_pos_of_stepsize_mem_Ioo μ hτ0 hτ1
  have hσ_pos : 0 < A.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hA_ne
  have hσ_le : A.minPosSingularValue ^ 2 ≤ ‖A‖ ^ 2 :=
    pow_le_pow_left₀ A.minPosSingularValue_nonneg A.minPosSingularValue_le_opNorm 2
  have hfac_pos : 0 < τ * (2 - τ * c * ‖A‖ ^ 2) := mul_pos hτ0 h2
  have hlow : 0 ≤ 1 - τ * ‖A‖ ^ 2 * (2 - τ * c * ‖A‖ ^ 2) := by
    rw [show 1 - τ * ‖A‖ ^ 2 * (2 - τ * c * ‖A‖ ^ 2) =
        (1 - τ * ‖A‖ ^ 2) ^ 2 + τ ^ 2 * (c - 1) * ‖A‖ ^ 4 by ring]
    exact add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hc1)) (by positivity))
  have hmono : τ * A.minPosSingularValue ^ 2 * (2 - τ * c * ‖A‖ ^ 2) ≤
      τ * ‖A‖ ^ 2 * (2 - τ * c * ‖A‖ ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hσ_le hfac_pos.le]
  have hpos_term : 0 < τ * A.minPosSingularValue ^ 2 * (2 - τ * c * ‖A‖ ^ 2) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- One-step linear residual contraction when `b ∈ LinearMap.range A.toEuclideanLin` and `0 < τ < 2
/ (c * ‖A‖ ^ 2)`. -/
theorem integral_sq_residual_sgdasStep_le_of_mem_range {m d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {c : ℝ} [IsIsotropicSampling μ c]
    {A : Matrix (Fin m) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hb : b ∈ LinearMap.range A.toEuclideanLin) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 2 / (c * ‖A‖ ^ 2)) (v : EuclideanSpace ℝ (Fin d)) :
    let β := 1 - τ * A.minPosSingularValue ^ 2 * (2 - τ * c * ‖A‖ ^ 2)
    0 ≤ β ∧ β < 1 ∧
      ∫ x, ‖A.toEuclideanLin (sgdasStep A b τ v x) - b‖ ^ 2 ∂μ ≤
        β * ‖A.toEuclideanLin v - b‖ ^ 2 := by
  dsimp only
  obtain ⟨hβ0, hβ1⟩ := sgdasResidualFactor_mem_Ico μ A hτ0 hτ1
  have hfac_pos := mul_two_sub_pos_of_mem_Ioo hτ0 hτ1
  have hcoerc := sq_minPosSingularValue_mul_norm_sq_le_norm_transpose_sq_of_mem_range
    A (Submodule.sub_mem _ (LinearMap.mem_range_self _ v) hb)
  have hstep := integral_sq_residual_sgdasStep_le μ (c := c) A b τ v
  have hmul := mul_le_mul_of_nonneg_left hcoerc hfac_pos.le
  exact ⟨hβ0, hβ1, by linarith⟩

/-- Full-trajectory linear residual convergence when `b ∈ LinearMap.range A.toEuclideanLin` and `0 <
τ < 2 / (c * ‖A‖ ^ 2)`. -/
theorem integral_sq_residual_sgdasIter_const_le_of_mem_range {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    [IsIsotropicSampling μ c] {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) {A : Matrix (Fin m) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hb : b ∈ LinearMap.range A.toEuclideanLin) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 2 / (c * ‖A‖ ^ 2))
    (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    let β := 1 - τ * A.minPosSingularValue ^ 2 * (2 - τ * c * ‖A‖ ^ 2)
    0 ≤ β ∧ β < 1 ∧
      ∫ ω, ‖A.toEuclideanLin (sgdasIter A b (fun _ ↦ τ) v₀ X (k + 1) ω) - b‖ ^ 2 ∂P ≤
        β ^ (k + 1) * ‖A.toEuclideanLin v₀ - b‖ ^ 2 := by
  dsimp only
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  obtain ⟨hβ0, hβ1⟩ := sgdasResidualFactor_mem_Ico μ A hτ0 hτ1
  set β := 1 - τ * A.minPosSingularValue ^ 2 * (2 - τ * c * ‖A‖ ^ 2)
  have hfac_pos := mul_two_sub_pos_of_mem_Ioo hτ0 hτ1
  have hstep : ∀ j,
      ∫ ω, ‖A.toEuclideanLin (sgdasIter A b (fun _ ↦ τ) v₀ X (j + 1) ω) - b‖ ^ 2 ∂P ≤
        β * ∫ ω, ‖A.toEuclideanLin (sgdasIter A b (fun _ ↦ τ) v₀ X j ω) - b‖ ^ 2 ∂P := fun j ↦ by
    have htraj := integral_sq_residual_sgdasIter_succ_le (c := c) hind hX A b (fun _ ↦ τ) v₀ j
    have h1 := integrable_sq_residual_sgdasIter μ c hind hX A b (fun _ ↦ τ) v₀ j
    have h2 := integrable_sq_normal_residual_sgdasIter μ c hind hX A b (fun _ ↦ τ) v₀ j
    have hint := integral_mono (h1.const_mul _) h2 fun ω ↦
      sq_minPosSingularValue_mul_norm_sq_le_norm_transpose_sq_of_mem_range A
        (Submodule.sub_mem _ (LinearMap.mem_range_self _ _) hb)
    rw [integral_const_mul] at hint
    nlinarith [mul_le_mul_of_nonneg_left hint hfac_pos.le]
  have hpow := le_pow_mul_of_step_le
    (a := fun j ↦ ∫ ω, ‖A.toEuclideanLin (sgdasIter A b (fun _ ↦ τ) v₀ X j ω) - b‖ ^ 2 ∂P)
    hβ0 hstep (k + 1)
  have hb0 : ∫ ω, ‖A.toEuclideanLin (sgdasIter A b (fun _ ↦ τ) v₀ X 0 ω) - b‖ ^ 2 ∂P =
      ‖A.toEuclideanLin v₀ - b‖ ^ 2 := by simp [sgdasIter_zero]
  rw [hb0] at hpow
  exact ⟨hβ0, hβ1, hpow⟩

/-- Optimal residual contraction corollary: for `τ = (c * ‖A‖ ^ 2)⁻¹`, `0 < A.minPosSingularValue`,
and `b ∈ LinearMap.range A.toEuclideanLin`, `E[‖A v^k - b‖²] ≤ (1 - A.minPosSingularValue ^ 2 /
(c * ‖A‖ ^ 2)) ^ k * ‖A v⁰ - b‖²`. -/
theorem integral_sq_residual_sgdasIter_opt_le_of_mem_range {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    [IsIsotropicSampling μ c] {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) {A : Matrix (Fin m) (Fin d) ℝ}
    (hA : 0 < A.minPosSingularValue) {b : EuclideanSpace ℝ (Fin m)}
    (hb : b ∈ LinearMap.range A.toEuclideanLin) (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    let τ := (c * ‖A‖ ^ 2)⁻¹
    ∫ ω, ‖A.toEuclideanLin (sgdasIter A b (fun _ ↦ τ) v₀ X k ω) - b‖ ^ 2 ∂P ≤
      (1 - A.minPosSingularValue ^ 2 / (c * ‖A‖ ^ 2)) ^ k * ‖A.toEuclideanLin v₀ - b‖ ^ 2 := by
  dsimp only
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have : NeZero d := ⟨fun hd0 ↦ by
    subst hd0
    exact (A.minPosSingularValue_pos_iff.mp hA) (Matrix.ext fun _ j ↦ Fin.elim0 j)⟩
  set τ := (c * ‖A‖ ^ 2)⁻¹
  have hC_pos : 0 < c * ‖A‖ ^ 2 := mul_pos (zero_lt_one.trans_le (one_le_constant μ c))
    (sq_pos_of_pos (hA.trans_le A.minPosSingularValue_le_opNorm))
  have hτ1 : τ < 2 / (c * ‖A‖ ^ 2) := by
    simpa only [τ, ← one_div] using div_lt_div_of_pos_right one_lt_two hC_pos
  have hβ_eq : 1 - τ * A.minPosSingularValue ^ 2 * (2 - τ * c * ‖A‖ ^ 2) =
      1 - A.minPosSingularValue ^ 2 / (c * ‖A‖ ^ 2) := by
    rw [mul_assoc τ c, inv_mul_cancel₀ hC_pos.ne']; simp only [τ, div_eq_mul_inv]; ring
  cases k with
  | zero => simp [sgdasIter_zero]
  | succ k' =>
      obtain ⟨_, _, hle⟩ := integral_sq_residual_sgdasIter_const_le_of_mem_range hind hX hb
        (inv_pos.mpr hC_pos) hτ1 v₀ k'
      rwa [hβ_eq] at hle

end ResidualConvergence

section Witness

private lemma witness_ATA_eigen :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2], ![0, 0]]
    Aᵀ * A = Matrix.of ![![5, 4], ![4, 5]] ∧
      ‖A‖ = 3 ∧ A.minSingularValue = 1 ∧ A.minPosSingularValue = 1 := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2], ![0, 0]]
  have hATA : Aᵀ * A = Matrix.of ![![5, 4], ![4, 5]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hG := isHermitian_transpose_mul_self_real A
  have hGs : (Aᵀ * A).IsSymm := isHermitian_iff_isSymm.mp hG
  have hlo : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Aᵀ * A := by
    rw [smul_one_le_iff_le_dotProduct hGs]; intro x
    rw [hATA, show x ⬝ᵥ Matrix.of ![![5, 4], ![4, 5]] *ᵥ x =
        x 0 ^ 2 + x 1 ^ 2 + (2 * x 0 + 2 * x 1) ^ 2 by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
    simp [dotProduct, Fin.sum_univ_two, sq]; linarith [sq_nonneg (2 * x 0 + 2 * x 1)]
  have hhi : Aᵀ * A ≤ (9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [le_smul_one_iff_dotProduct_le hGs]; intro x
    rw [hATA, show x ⬝ᵥ Matrix.of ![![5, 4], ![4, 5]] *ᵥ x =
        9 * (x 0 ^ 2 + x 1 ^ 2) - (2 * x 0 - 2 * x 1) ^ 2 by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
    simp [dotProduct, Fin.sum_univ_two, sq]; linarith [sq_nonneg (2 * x 0 - 2 * x 1)]
  have hv1 : (Aᵀ * A) *ᵥ ![1, -1] = ![1, -1] := by
    rw [hATA]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hv2 : (Aᵀ * A) *ᵥ ![1, 1] = ![9, 9] := by
    rw [hATA]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hmin_eq : hG.minEigenvalue = 1 := le_antisymm (by
    have h := hG.minEigenvalue_mul_dotProduct_le ![1, -1]
    rw [hv1] at h; simp [dotProduct, Fin.sum_univ_two] at h; linarith)
    ((smul_one_le_iff_le_minEigenvalue hG 1).mp hlo)
  have hmax_eq : hG.maxEigenvalue = 9 := le_antisymm
    ((le_smul_one_iff_maxEigenvalue_le hG 9).mp hhi) (by
    have h := hG.dotProduct_le_maxEigenvalue_mul ![1, 1]
    rw [hv2] at h; simp [dotProduct, Fin.sum_univ_two] at h; linarith)
  have hnorm : ‖A‖ = 3 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
    rw [← maxEigenvalue_transpose_mul_self_eq_l2_opNorm_sq A, hmax_eq]; norm_num
  have hmin : A.minSingularValue = 1 := (sq_eq_sq₀ A.minSingularValue_nonneg zero_le_one).mp <| by
    rw [← minEigenvalue_transpose_mul_self_eq_sq_minSingularValue A, hmin_eq]; norm_num
  exact ⟨hATA, hnorm, hmin, (Matrix.minPosSingularValue_eq_minSingularValue_of_injective
    (A.minSingularValue_pos_iff.mp (by rw [hmin]; exact zero_lt_one)).2).trans hmin⟩

/-- **Joint intended-domain non-vacuity witness**: for the non-diagonal full-column-rank matrix
`A = Matrix.of ![![2, 1], ![1, 2], ![0, 0]]`, isotropic Rademacher law `rademacherVecMeasure 2`
(`c = 2`), nonzero target `b = A v̂`, nonzero initial point `v₀ ≠ v̂`, optimal stepsize
`τ = sgdasOptStepsize A 2 = 1 / 10`, and nonzero inconsistent perturbation `r = r' + r''` with
`r' ∈ rg A` and `r'' ∈ (rg A)ᗮ`, `thm:onestep`, `thm:inconsistent-estimate`, and
`thm:linearconvergenceresidual` hold simultaneously on an explicit i.i.d. trajectory `(Ω, P, X)`.
-/
theorem sgdas_joint_convergence_witness :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2], ![0, 0]]
    let μ := rademacherVecMeasure 2
    let v_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let b : EuclideanSpace ℝ (Fin 3) := A.toEuclideanLin v_hat
    let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let r' : EuclideanSpace ℝ (Fin 3) := A.toEuclideanLin (WithLp.toLp 2 ![0, 1])
    let r'' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 5]
    let r := r' + r''
    let τ := sgdasOptStepsize A 2
    let lam := (isHermitian_sgdasStepMatrix A τ 2).spectralRadius
    let β := 1 - τ * A.minPosSingularValue ^ 2 * (2 - τ * 2 * ‖A‖ ^ 2)
    b ≠ 0 ∧ v₀ ≠ 0 ∧ r' ≠ 0 ∧ r'' ≠ 0 ∧ τ = 1 / 10 ∧ lam = 41 / 50 ∧ β = 49 / 50 ∧
      b ∈ LinearMap.range A.toEuclideanLin ∧ r' ∈ LinearMap.range A.toEuclideanLin ∧
      r'' ∈ (LinearMap.range A.toEuclideanLin)ᗮ ∧
      0 < τ ∧ τ < 2 / (2 * ‖A‖ ^ 2) ∧ lam < 1 ∧ 0 ≤ β ∧ β < 1 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
        iIndepFun X P ∧ (∀ i, HasLaw (X i) μ P) ∧
        (∀ k, ∫ ω, ‖sgdasIter A b (fun _ ↦ τ) v₀ X (k + 1) ω - v_hat‖ ^ 2 ∂P ≤
          (41 / 50 : ℝ) ^ (k + 1) * ‖v₀ - v_hat‖ ^ 2) ∧
        (∀ k, ∫ ω, ‖sgdasIter A (b + r) (fun _ ↦ τ) v₀ X (k + 1) ω - v_hat‖ ^ 2 ∂P ≤
          (91 / 100 : ℝ) ^ (k + 1) * ‖v₀ - v_hat‖ ^ 2 +
            τ ^ 2 * (2 * ((1 - lam) * 2 + 2 * ‖1 - (τ * 2) • (Aᵀ * A)‖ ^ 2) / (1 - lam) ^ 2) *
              ‖Aᵀ.toEuclideanLin r'‖ ^ 2) ∧
        (∀ k, ∫ ω, ‖A.toEuclideanLin (sgdasIter A b (fun _ ↦ τ) v₀ X (k + 1) ω) - b‖ ^ 2 ∂P ≤
          (49 / 50 : ℝ) ^ (k + 1) * ‖A.toEuclideanLin v₀ - b‖ ^ 2) := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2], ![0, 0]]
  let μ := rademacherVecMeasure 2
  let _ : IsIsotropicSampling μ 2 := by simpa [μ] using isIsotropicSampling_rademacherVecMeasure 2
  let v_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b : EuclideanSpace ℝ (Fin 3) := A.toEuclideanLin v_hat
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let r' : EuclideanSpace ℝ (Fin 3) := A.toEuclideanLin (WithLp.toLp 2 ![0, 1])
  let r'' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 5]
  let r := r' + r''
  let τ := sgdasOptStepsize A 2
  let lam := (isHermitian_sgdasStepMatrix A τ 2).spectralRadius
  let β := 1 - τ * A.minPosSingularValue ^ 2 * (2 - τ * 2 * ‖A‖ ^ 2)
  obtain ⟨_, hnorm, hmin, hminpos⟩ := witness_ATA_eigen
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0; simp [b, A, v_hat] at h
  have hv0_ne : v₀ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0; simp [v₀] at h
  have hr'_ne : r' ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0; simp [r', A] at h
  have hr''_ne : r'' ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0; simp [r''] at h
  have hτ_eq : τ = 1 / 10 := by
    rw [show τ = sgdasOptStepsize A 2 from rfl, sgdasOptStepsize_def, hnorm, hmin]; norm_num
  have hlam_eq : lam = 41 / 50 := by
    simp only [lam, τ]
    rw [spectralRadius_sgdasStepMatrix_optStepsize A
      (norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)) (by norm_num), hnorm, hmin]; norm_num
  have hβ_eq : β = 49 / 50 := by
    rw [show β = 1 - τ * A.minPosSingularValue ^ 2 * (2 - τ * 2 * ‖A‖ ^ 2) from rfl,
      hτ_eq, hminpos, hnorm]; norm_num
  have hr''_mem : r'' ∈ (LinearMap.range A.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩
    simp [r'', A, PiLp.inner_apply, Fin.sum_univ_three, Matrix.toEuclideanLin, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  have hτ0 : 0 < τ := by rw [hτ_eq]; norm_num
  have hτ1 : τ < 2 / (2 * ‖A‖ ^ 2) := by rw [hτ_eq, hnorm]; norm_num
  have hlam_lt : lam < 1 := by rw [hlam_eq]; norm_num
  have hβ0 : 0 ≤ β := by rw [hβ_eq]; norm_num
  have hβ1 : β < 1 := by rw [hβ_eq]; norm_num
  obtain ⟨Ω, _, P, X, _, hX_law, hX_ind, _⟩ := exists_iid ℕ μ
  refine ⟨hb_ne, hv0_ne, hr'_ne, hr''_ne, hτ_eq, hlam_eq, hβ_eq, LinearMap.mem_range_self _ v_hat,
    LinearMap.mem_range_self _ _, hr''_mem, hτ0, hτ1, hlam_lt, hβ0, hβ1,
    Ω, inferInstance, P, X, hX_ind, hX_law, ?_, ?_, ?_⟩
  · intro k
    have h1 := (integral_sq_sub_sgdasIter_const_linear_conv hX_ind hX_law (v_hat := v_hat)
      rfl hlam_lt v₀).1 k
    rw [show (isHermitian_sgdasStepMatrix A τ 2).spectralRadius = 41 / 50 from hlam_eq]
      at h1
    exact h1
  · intro k
    have h2 := integral_sq_sub_sgdasIter_add_le hX_ind hX_law (v_hat := v_hat) rfl (r := r) rfl
      hr''_mem hlam_lt v₀ k
    dsimp only at h2
    rw [show (1 + (isHermitian_sgdasStepMatrix A τ 2).spectralRadius) / 2 = 91 / 100 by
      change (1 + lam) / 2 = 91 / 100; rw [hlam_eq]; norm_num] at h2
    exact h2
  · intro k
    have h3 := (integral_sq_residual_sgdasIter_const_le_of_mem_range hX_ind hX_law
      (LinearMap.mem_range_self _ v_hat) hτ0 hτ1 v₀ k).2.2
    rw [show 1 - τ * A.minPosSingularValue ^ 2 * (2 - τ * 2 * ‖A‖ ^ 2) = 49 / 50 from hβ_eq]
      at h3
    exact h3

end Witness

end Papers.arxiv_2306_01946

end

end
