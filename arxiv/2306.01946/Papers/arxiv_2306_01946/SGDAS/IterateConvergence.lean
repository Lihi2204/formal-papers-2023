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

/-!
# SGDAS Iterate Convergence for Consistent and Inconsistent Linear Systems

Formalization of Theorems `\label{thm:taubound}`, and
`\label{thm:inconsistent-estimate}` in Section 3.1 of `arXiv:2306.01946v2`:

1. **Consistent-system energy descent**: exact one-step identity,
   deterministic and full-trajectory expectation decrease bounds, and monotone convergence of
   `E[‖v^k - v̂‖²]` when `0 < τ k < 2 / (c * ‖A‖²)`.
2. **Contraction-factor rate**: quadratic-form identity
   `E[‖sgdasStep A b τ v x - v̂‖²] = ⟪v - v̂, (sgdasStepMatrix A τ c) (v - v̂)⟫`, spectral-radius
   rate `λ^k`, and convergence to `0` when `λ < 1`.
3. **Inconsistent linear systems**: semi-convergence bound for
   `b + r` with `A v̂ = b` and `r = r' + r''`, `r'' ∈ (rg A)ᗮ`.

## Main declarations

- **Consistent convergence**: `stepsize_mem_Ioo_of_sgdasStepMatrix_spectralRadius_lt_one`,
  `integral_sq_sub_sgdasStep_eq`, `integral_sq_sub_sgdasStep_le`,
  `integral_sq_sub_sgdasIter_succ_le`, `antitone_and_tendsto_integral_sq_sub_sgdasIter`,
  `integral_sq_sub_sgdasStep_eq_inner`, `integral_sq_sub_sgdasStep_le_spectralRadius`,
  `integral_sq_sub_sgdasIter_const_le_spectralRadius`,
  `integral_sq_sub_sgdasIter_const_linear_conv`.
- **Inconsistent systems**: `integral_sq_sub_sgdasStep_add_le`,
  `integral_sq_sub_sgdasIter_add_le`, `integral_sq_sub_sgdasIter_add_starProjection_le`.

## Source correspondence (`ip_article.tex`)

- `\label{thm:taubound}`: `integral_sq_sub_sgdasStep_le`, `integral_sq_sub_sgdasIter_succ_le`,
  `antitone_and_tendsto_integral_sq_sub_sgdasIter`.
- `\label{thm:onestep}`: `integral_sq_sub_sgdasStep_eq_inner`,
  `integral_sq_sub_sgdasStep_le_spectralRadius`,
  `integral_sq_sub_sgdasIter_const_le_spectralRadius`,
  `integral_sq_sub_sgdasIter_const_linear_conv`,
  `stepsize_mem_Ioo_of_sgdasStepMatrix_spectralRadius_lt_one`.
- `\label{thm:inconsistent-estimate}`: `integral_sq_sub_sgdasStep_add_le`,
  `integral_sq_sub_sgdasIter_add_le`, `integral_sq_sub_sgdasIter_add_starProjection_le`.

## Formalization Notes

- `\label{thm:taubound}`: `strictly decreasing` fails when `A v^k = b`; proved non-increasing
  (`Antitone`) and convergent (`Erratum 6`).
- `\label{thm:inconsistent-estimate}`: omits `λ < 1` (only in remark); enforced `λ < 1` and
  omitted redundant `0 < τ < 2 / (c ‖A‖²)` and `r' ∈ rg A` (`Erratum 5`).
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

private lemma transpose_mul_self_toEuclideanLin {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (Aᵀ * A).toEuclideanLin x = Aᵀ.toEuclideanLin (A.toEuclideanLin x) := by
  ext i; simp [Matrix.mulVec_mulVec]

private lemma norm_toEuclideanLin_le_l2_opNorm {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  have h := A.l2_opNorm_mulVec x; change ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ at h; exact h

private lemma norm_toEuclideanLin_transpose_le_l2_opNorm {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : ‖Aᵀ.toEuclideanLin y‖ ≤ ‖A‖ * ‖y‖ := by
  have h := norm_toEuclideanLin_le_l2_opNorm Aᵀ y
  rwa [show ‖Aᵀ‖ = ‖A‖ by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]] at h

private lemma norm_sub_sq_le_two {E : Type*} [NormedAddCommGroup E] (u w : E) :
    ‖u - w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h2 : (‖u‖ + ‖w‖) ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u‖ - ‖w‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u w) 2).trans h2

section ConsistentConvergence

/-- Under `[NeZero d]` and `[IsIsotropicSampling μ c]`, `ρ(sgdasStepMatrix A τ c) < 1` already
implies `A ≠ 0 ∧ 0 < τ ∧ τ < 2 / (c * ‖A‖ ^ 2)`. -/
theorem stepsize_mem_Ioo_of_sgdasStepMatrix_spectralRadius_lt_one {m d : ℕ} [NeZero d]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {c : ℝ} [IsIsotropicSampling μ c]
    {A : Matrix (Fin m) (Fin d) ℝ} {τ : ℝ}
    (hlam : (isHermitian_sgdasStepMatrix A τ c).spectralRadius < 1) :
    A ≠ 0 ∧ 0 < τ ∧ τ < 2 / (c * ‖A‖ ^ 2) :=
  stepsize_mem_Ioo_of_sgdasStepMatrix_spectralRadius_lt_one_of_one_le
    (one_le_constant μ c) hlam

private lemma sgdas_step_sub_norm_sq_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (v v_hat x : EuclideanSpace ℝ (Fin d))
    (hb : A.toEuclideanLin v_hat = b) :
    ‖sgdasStep A b τ v x - v_hat‖ ^ 2 =
      ‖v - v_hat‖ ^ 2 - 2 * τ * (⟪A.toEuclideanLin (v - v_hat), A.toEuclideanLin x⟫_ℝ *
        ⟪v - v_hat, x⟫_ℝ) +
        τ ^ 2 * (⟪A.toEuclideanLin (v - v_hat), A.toEuclideanLin x⟫_ℝ ^ 2 * ‖x‖ ^ 2) := by
  have hres : A.toEuclideanLin v - b = A.toEuclideanLin (v - v_hat) := by rw [← hb, map_sub]
  rw [sgdasStep_apply, hres, sub_right_comm, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    real_inner_smul_right, mul_pow, sq_abs]
  ring

private lemma sgdas_step_sub_integrable {m d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (c : ℝ) [IsIsotropicSampling μ c] (A : Matrix (Fin m) (Fin d) ℝ)
    (τ : ℝ) (e : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ ‖e‖ ^ 2) μ ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        2 * τ * (⟪A.toEuclideanLin e, A.toEuclideanLin x⟫_ℝ * ⟪e, x⟫_ℝ)) μ ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        τ ^ 2 * (⟪A.toEuclideanLin e, A.toEuclideanLin x⟫_ℝ ^ 2 * ‖x‖ ^ 2)) μ := by
  refine ⟨integrable_const _, ?_,
    (integrable_inner_toEuclideanLin_sq_mul_norm_sq μ c A (A.toEuclideanLin e)).const_mul _⟩
  simp_rw [inner_toEuclideanLin_eq_transpose A]
  exact (integrable_inner_mul_inner (IsIsotropicSampling.memLp_two μ c) _ _).const_mul _

/-- Exact one-step expected squared distance identity for SGDAS at `A v_hat = b`. -/
theorem integral_sq_sub_sgdasStep_eq {m d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    [IsIsotropicSampling μ c] {A : Matrix (Fin m) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {v_hat : EuclideanSpace ℝ (Fin d)} (hb : A.toEuclideanLin v_hat = b) (τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ‖sgdasStep A b τ v x - v_hat‖ ^ 2 ∂μ =
      ‖v - v_hat‖ ^ 2 - 2 * τ * ‖A.toEuclideanLin v - b‖ ^ 2 +
        τ ^ 2 * c * ‖Aᵀ.toEuclideanLin (A.toEuclideanLin v - b)‖ ^ 2 := by
  have hmem := IsIsotropicSampling.memLp_two μ c
  have hiso := IsIsotropicSampling.secondMomentMatrix_id (μ := μ) (c := c)
  have hres : A.toEuclideanLin v - b = A.toEuclideanLin (v - v_hat) := by rw [← hb, map_sub]
  simp_rw [sgdas_step_sub_norm_sq_eq A b τ v v_hat _ hb]
  obtain ⟨h1, h2, h3⟩ := sgdas_step_sub_integrable μ c A τ (v - v_hat)
  have h12 : Integrable (fun x ↦ ‖v - v_hat‖ ^ 2 -
      2 * τ * (⟪A.toEuclideanLin (v - v_hat), A.toEuclideanLin x⟫_ℝ * ⟪v - v_hat, x⟫_ℝ)) μ :=
    h1.sub h2
  rw [integral_add h12 h3, integral_sub h1 h2]
  have hint1 : ∫ _ : EuclideanSpace ℝ (Fin d), ‖v - v_hat‖ ^ 2 ∂μ = ‖v - v_hat‖ ^ 2 := by simp
  have hint2 : ∫ x : EuclideanSpace ℝ (Fin d),
      2 * τ * (⟪A.toEuclideanLin (v - v_hat), A.toEuclideanLin x⟫_ℝ * ⟪v - v_hat, x⟫_ℝ) ∂μ =
      2 * τ * ‖A.toEuclideanLin v - b‖ ^ 2 := by
    rw [integral_const_mul]; simp_rw [inner_toEuclideanLin_eq_transpose A]
    rw [integral_inner_mul_inner_eq hmem hiso, ← inner_toEuclideanLin_eq_transpose,
      real_inner_self_eq_norm_sq, hres]
  have hint3 : ∫ x : EuclideanSpace ℝ (Fin d),
      τ ^ 2 * (⟪A.toEuclideanLin (v - v_hat), A.toEuclideanLin x⟫_ℝ ^ 2 * ‖x‖ ^ 2) ∂μ =
      τ ^ 2 * c * ‖Aᵀ.toEuclideanLin (A.toEuclideanLin v - b)‖ ^ 2 := by
    rw [integral_const_mul, integral_inner_toEuclideanLin_sq_mul_norm_sq μ c, hres]; ring
  rw [hint1, hint2, hint3]

/-- One-step deterministic-`v` expectation bound: for `A v_hat = b` and any `τ : ℝ`, expected
squared distance decreases by at least `τ * (2 - τ * c * ‖A‖ ^ 2) * ‖A v - b‖ ^ 2`. -/
theorem integral_sq_sub_sgdasStep_le {m d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) {c : ℝ}
    [IsIsotropicSampling μ c] {A : Matrix (Fin m) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {v_hat : EuclideanSpace ℝ (Fin d)} (hb : A.toEuclideanLin v_hat = b) (τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ‖sgdasStep A b τ v x - v_hat‖ ^ 2 ∂μ ≤
      ‖v - v_hat‖ ^ 2 - τ * (2 - τ * c * ‖A‖ ^ 2) * ‖A.toEuclideanLin v - b‖ ^ 2 := by
  rw [integral_sq_sub_sgdasStep_eq μ c hb τ v]
  by_cases hd : d = 0
  · subst hd
    have hv : v = 0 := Subsingleton.elim _ _
    have hb0 : b = 0 := by rw [← hb, Subsingleton.elim v_hat 0, map_zero]
    simp [hv, hb0]
  · have : NeZero d := ⟨hd⟩
    have hc_nn : 0 ≤ c := zero_le_one.trans (one_le_constant μ c)
    have hnorm : ‖Aᵀ.toEuclideanLin (A.toEuclideanLin v - b)‖ ^ 2 ≤
        ‖A‖ ^ 2 * ‖A.toEuclideanLin v - b‖ ^ 2 := by
      calc ‖Aᵀ.toEuclideanLin (A.toEuclideanLin v - b)‖ ^ 2
          ≤ (‖A‖ * ‖A.toEuclideanLin v - b‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_transpose_le_l2_opNorm A _) 2
        _ = ‖A‖ ^ 2 * ‖A.toEuclideanLin v - b‖ ^ 2 := by ring
    linarith [mul_le_mul_of_nonneg_left hnorm (mul_nonneg (sq_nonneg τ) hc_nn)]

private lemma sq_norm_sub_sgdasStep_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (v_hat v x : EuclideanSpace ℝ (Fin d)) :
    ‖sgdasStep A b τ v x - v_hat‖ ^ 2 ≤
      ((4 + 8 * τ ^ 2 * ‖A‖ ^ 4) * ‖v‖ ^ 2 +
        (8 * τ ^ 2 * ‖A‖ ^ 2 * ‖b‖ ^ 2 + 2 * ‖v_hat‖ ^ 2)) * (‖x‖ ^ 4 + 1) := by
  have h1 := norm_sub_sq_le_two (sgdasStep A b τ v x) v_hat
  have h2 := sq_norm_sgdasStep_le A b τ v x
  have hv_hat : 2 * ‖v_hat‖ ^ 2 ≤ 2 * ‖v_hat‖ ^ 2 * (‖x‖ ^ 4 + 1) := by
    simpa using mul_le_mul_of_nonneg_left
      (by linarith [pow_nonneg (norm_nonneg x) 4] : 1 ≤ ‖x‖ ^ 4 + 1)
      (by positivity : 0 ≤ 2 * ‖v_hat‖ ^ 2)
  linarith

/-- Full-trajectory one-step expectation bound over `P`. -/
theorem integral_sq_sub_sgdasIter_succ_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {c : ℝ} [IsIsotropicSampling μ c]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    {A : Matrix (Fin m) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {v_hat : EuclideanSpace ℝ (Fin d)} (hb : A.toEuclideanLin v_hat = b)
    (τ : ℕ → ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ∫ ω, ‖sgdasIter A b τ v₀ X (k + 1) ω - v_hat‖ ^ 2 ∂P ≤
      ∫ ω, ‖sgdasIter A b τ v₀ X k ω - v_hat‖ ^ 2 ∂P -
        τ k * (2 - τ k * c * ‖A‖ ^ 2) *
          ∫ ω, ‖A.toEuclideanLin (sgdasIter A b τ v₀ X k ω) - b‖ ^ 2 ∂P := by
  have hcont : Continuous (Function.uncurry fun v x ↦ ‖sgdasStep A b (τ k) v x - v_hat‖ ^ 2) :=
    ((continuous_sgdasStep A b (τ k)).sub continuous_const).norm.pow 2
  have h1 := integrable_sq_sub_sgdasIter μ c hind hX A b τ v₀ v_hat k
  have h2 := integrable_sq_residual_sgdasIter μ c hind hX A b τ v₀ k
  have hψ : Integrable (fun ω ↦ ‖sgdasIter A b τ v₀ X k ω - v_hat‖ ^ 2 -
      τ k * (2 - τ k * c * ‖A‖ ^ 2) *
        ‖A.toEuclideanLin (sgdasIter A b τ v₀ X k ω) - b‖ ^ 2) P :=
    h1.sub (h2.const_mul _)
  have hmono := integral_sgdasIter_succ_mono μ c hind hX A b τ v₀ k hcont
    (fun v x ↦ ⟨sq_nonneg _, sq_norm_sub_sgdasStep_le A b (τ k) v_hat v x⟩) hψ
    (fun v ↦ integral_sq_sub_sgdasStep_le μ hb (τ k) v)
  simp_rw [sgdasIter_succ]
  rw [integral_sub h1 (h2.const_mul _), integral_const_mul] at hmono
  exact hmono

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

/-- Monotone non-increasing and convergent distance expectations when `0 < τ k < 2 / (c * ‖A‖ ^ 2)`
for all `k`. -/
theorem antitone_and_tendsto_integral_sq_sub_sgdasIter {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    [IsIsotropicSampling μ c] {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) {A : Matrix (Fin m) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {v_hat : EuclideanSpace ℝ (Fin d)} (hb : A.toEuclideanLin v_hat = b) {τ : ℕ → ℝ}
    (hτ : ∀ k, 0 < τ k ∧ τ k < 2 / (c * ‖A‖ ^ 2)) (v₀ : EuclideanSpace ℝ (Fin d)) :
    Antitone (fun k ↦ ∫ ω, ‖sgdasIter A b τ v₀ X k ω - v_hat‖ ^ 2 ∂P) ∧
      ∃ L : ℝ, 0 ≤ L ∧
        Tendsto (fun k ↦ ∫ ω, ‖sgdasIter A b τ v₀ X k ω - v_hat‖ ^ 2 ∂P) atTop (nhds L) :=
  antitone_and_tendsto_of_descent
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun k ↦ mul_two_sub_pos_of_mem_Ioo (hτ k).1 (hτ k).2)
    (fun k ↦ integral_sq_sub_sgdasIter_succ_le (c := c) hind hX hb τ v₀ k)

/-- Exact matrix quadratic form identity for one SGDAS step:
`∫ x, ‖sgdasStep A b τ v x - v_hat‖ ^ 2 ∂μ = ⟪v - v_hat, (sgdasStepMatrix A τ c) (v - v_hat)⟫`.
-/
theorem integral_sq_sub_sgdasStep_eq_inner {m d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (c : ℝ) [IsIsotropicSampling μ c] {A : Matrix (Fin m) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {v_hat : EuclideanSpace ℝ (Fin d)}
    (hb : A.toEuclideanLin v_hat = b) (τ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ‖sgdasStep A b τ v x - v_hat‖ ^ 2 ∂μ =
      ⟪v - v_hat, (sgdasStepMatrix A τ c).toEuclideanLin (v - v_hat)⟫_ℝ := by
  rw [integral_sq_sub_sgdasStep_eq μ c hb τ v]
  set e := v - v_hat
  have hres : A.toEuclideanLin v - b = A.toEuclideanLin e := by rw [← hb, map_sub]
  have hquad1 : ‖A.toEuclideanLin e‖ ^ 2 = ⟪e, (Aᵀ * A).toEuclideanLin e⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_eq_transpose, real_inner_comm,
      ← transpose_mul_self_toEuclideanLin]
  have hquad2 : ‖Aᵀ.toEuclideanLin (A.toEuclideanLin e)‖ ^ 2 =
      ⟪e, ((Aᵀ * A) * (Aᵀ * A)).toEuclideanLin e⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← transpose_mul_self_toEuclideanLin,
      inner_toEuclideanLin_eq_transpose, real_inner_comm]
    have hT : (Aᵀ * A)ᵀ = Aᵀ * A :=
      isHermitian_iff_isSymm.mp (isHermitian_transpose_mul_self_real A)
    have hmul : ((Aᵀ * A) * (Aᵀ * A)).toEuclideanLin e =
        (Aᵀ * A).toEuclideanLin ((Aᵀ * A).toEuclideanLin e) := by
      ext i; simp [Matrix.mulVec_mulVec]
    rw [hT, ← hmul]
  rw [sgdasStepMatrix_expand]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, inner_add_right, inner_sub_right, real_inner_smul_right]
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin e = e := by simp [Matrix.toEuclideanLin]
  rw [h1, real_inner_self_eq_norm_sq, ← map_sub, hres, hquad1, hquad2]

private lemma inner_toEuclideanLin_le_spectralRadius {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, M.toEuclideanLin u⟫_ℝ ≤ hM.spectralRadius * ‖u‖ ^ 2 := by
  rw [hM.spectralRadius_eq_l2_opNorm]
  calc ⟪u, M.toEuclideanLin u⟫_ℝ ≤ ‖u‖ * ‖M.toEuclideanLin u‖ := real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖M‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_l2_opNorm M u) (norm_nonneg u)
    _ = ‖M‖ * ‖u‖ ^ 2 := by ring

/-- One-step spectral-radius bound: for `[NeZero d]` and `A v_hat = b`, `∫ x, ‖sgdasStep A b τ v x -
v_hat‖ ^ 2 ∂μ ≤ lam * ‖v - v_hat‖ ^ 2`. -/
theorem integral_sq_sub_sgdasStep_le_spectralRadius {m d : ℕ} [NeZero d]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {c : ℝ} [IsIsotropicSampling μ c]
    {A : Matrix (Fin m) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {v_hat : EuclideanSpace ℝ (Fin d)} (hb : A.toEuclideanLin v_hat = b)
    (τ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ‖sgdasStep A b τ v x - v_hat‖ ^ 2 ∂μ ≤
      (isHermitian_sgdasStepMatrix A τ c).spectralRadius * ‖v - v_hat‖ ^ 2 := by
  rw [integral_sq_sub_sgdasStep_eq_inner μ c hb τ v]
  exact inner_toEuclideanLin_le_spectralRadius (isHermitian_sgdasStepMatrix A τ c) (v - v_hat)

/-- Unconditional full-trajectory geometric bound for constant stepsize `τ`. -/
theorem integral_sq_sub_sgdasIter_const_le_spectralRadius {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} [NeZero d] {μ : Measure (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    [IsIsotropicSampling μ c] {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) {A : Matrix (Fin m) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {v_hat : EuclideanSpace ℝ (Fin d)} (hb : A.toEuclideanLin v_hat = b)
    (τ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ∫ ω, ‖sgdasIter A b (fun _ ↦ τ) v₀ X k ω - v_hat‖ ^ 2 ∂P ≤
      (isHermitian_sgdasStepMatrix A τ c).spectralRadius ^ k * ‖v₀ - v_hat‖ ^ 2 := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set lam := (isHermitian_sgdasStepMatrix A τ c).spectralRadius
  have hstep : ∀ j,
      ∫ ω, ‖sgdasIter A b (fun _ ↦ τ) v₀ X (j + 1) ω - v_hat‖ ^ 2 ∂P ≤
        lam * ∫ ω, ‖sgdasIter A b (fun _ ↦ τ) v₀ X j ω - v_hat‖ ^ 2 ∂P := fun j ↦ by
    have h1 := integrable_sq_sub_sgdasIter μ c hind hX A b (fun _ ↦ τ) v₀ v_hat j
    have hcont : Continuous (Function.uncurry fun v x ↦ ‖sgdasStep A b τ v x - v_hat‖ ^ 2) :=
      ((continuous_sgdasStep A b τ).sub continuous_const).norm.pow 2
    have hmono := integral_sgdasIter_succ_mono μ c hind hX A b (fun _ ↦ τ) v₀ j hcont
      (fun v x ↦ ⟨sq_nonneg _, sq_norm_sub_sgdasStep_le A b τ v_hat v x⟩)
      (h1.const_mul lam) (fun v ↦ integral_sq_sub_sgdasStep_le_spectralRadius μ hb τ v)
    simp_rw [sgdasIter_succ]; rwa [integral_const_mul] at hmono
  have hpow := le_pow_mul_of_step_le
    (a := fun j ↦ ∫ ω, ‖sgdasIter A b (fun _ ↦ τ) v₀ X j ω - v_hat‖ ^ 2 ∂P)
    (isHermitian_sgdasStepMatrix A τ c).spectralRadius_nonneg hstep k
  simpa [sgdasIter_zero] using hpow

/-- Linear convergence of SGDAS iterates: when `lam < 1`, the expected squared error contracts as
`lam ^ (k + 1) * ‖v₀ - v_hat‖ ^ 2` and converges to `0`. -/
theorem integral_sq_sub_sgdasIter_const_linear_conv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} [NeZero d] {μ : Measure (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    [IsIsotropicSampling μ c] {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) {A : Matrix (Fin m) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {v_hat : EuclideanSpace ℝ (Fin d)} (hb : A.toEuclideanLin v_hat = b) {τ : ℝ}
    (hlam : (isHermitian_sgdasStepMatrix A τ c).spectralRadius < 1)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    let lam := (isHermitian_sgdasStepMatrix A τ c).spectralRadius
    (∀ k, ∫ ω, ‖sgdasIter A b (fun _ ↦ τ) v₀ X (k + 1) ω - v_hat‖ ^ 2 ∂P ≤
        lam ^ (k + 1) * ‖v₀ - v_hat‖ ^ 2) ∧
      Tendsto (fun k ↦ ∫ ω, ‖sgdasIter A b (fun _ ↦ τ) v₀ X k ω - v_hat‖ ^ 2 ∂P)
        atTop (nhds 0) := by
  dsimp only
  set lam := (isHermitian_sgdasStepMatrix A τ c).spectralRadius
  have hbd : ∀ k, ∫ ω, ‖sgdasIter A b (fun _ ↦ τ) v₀ X k ω - v_hat‖ ^ 2 ∂P ≤
      lam ^ k * ‖v₀ - v_hat‖ ^ 2 :=
    fun k ↦ integral_sq_sub_sgdasIter_const_le_spectralRadius hind hX hb τ v₀ k
  refine ⟨fun k ↦ hbd (k + 1), squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbd ?_⟩
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (isHermitian_sgdasStepMatrix A τ c).spectralRadius_nonneg hlam).mul_const
    (‖v₀ - v_hat‖ ^ 2)

end ConsistentConvergence

section InconsistentSystems

private lemma sgdas_step_sub_add_norm_sq_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b r : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (v v_hat x : EuclideanSpace ℝ (Fin d))
    (hb : A.toEuclideanLin v_hat = b) :
    ‖sgdasStep A (b + r) τ v x - v_hat‖ ^ 2 =
      ‖sgdasStep A b τ v x - v_hat‖ ^ 2 +
        2 * τ * (⟪r, A.toEuclideanLin x⟫_ℝ * ⟪v - v_hat, x⟫_ℝ) -
        2 * τ ^ 2 * (⟪r, A.toEuclideanLin x⟫_ℝ *
          ⟪A.toEuclideanLin (v - v_hat), A.toEuclideanLin x⟫_ℝ * ‖x‖ ^ 2) +
        τ ^ 2 * (⟪r, A.toEuclideanLin x⟫_ℝ ^ 2 * ‖x‖ ^ 2) := by
  have hres1 : A.toEuclideanLin v - b = A.toEuclideanLin (v - v_hat) := by rw [← hb, map_sub]
  have hres2 : A.toEuclideanLin v - (b + r) = A.toEuclideanLin (v - v_hat) - r := by
    rw [← hb, map_sub]; abel
  have hsq (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
      ‖u - s • x‖ ^ 2 = ‖u‖ ^ 2 - 2 * s * ⟪u, x⟫_ℝ + s ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, mul_pow, sq_abs]; ring
  rw [sgdasStep_apply, sgdasStep_apply, hres1, hres2, sub_right_comm v _ v_hat,
    sub_right_comm v _ v_hat, hsq, hsq, inner_sub_left]; ring

private lemma integral_sgdas_step_add_eq {m d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (c : ℝ) [IsIsotropicSampling μ c] {A : Matrix (Fin m) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {v_hat : EuclideanSpace ℝ (Fin d)}
    (hb : A.toEuclideanLin v_hat = b) (r : EuclideanSpace ℝ (Fin m))
    (τ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ‖sgdasStep A (b + r) τ v x - v_hat‖ ^ 2 ∂μ =
      ⟪v - v_hat, (sgdasStepMatrix A τ c).toEuclideanLin (v - v_hat)⟫_ℝ +
        2 * τ * ⟪v - v_hat, (1 - (τ * c) • (Aᵀ * A)).toEuclideanLin (Aᵀ.toEuclideanLin r)⟫_ℝ +
        τ ^ 2 * c * ‖Aᵀ.toEuclideanLin r‖ ^ 2 := by
  have hmem := IsIsotropicSampling.memLp_two μ c
  have hiso := IsIsotropicSampling.secondMomentMatrix_id (μ := μ) (c := c)
  have hint0 : Integrable (fun x ↦ ‖sgdasStep A b τ v x - v_hat‖ ^ 2) μ := by
    simp_rw [sgdas_step_sub_norm_sq_eq A b τ v v_hat _ hb]
    obtain ⟨h1, h2, h3⟩ := sgdas_step_sub_integrable μ c A τ (v - v_hat); exact (h1.sub h2).add h3
  have hint1 : Integrable (fun x ↦ 2 * τ * (⟪r, A.toEuclideanLin x⟫_ℝ * ⟪v - v_hat, x⟫_ℝ)) μ := by
    simp_rw [inner_toEuclideanLin_eq_transpose A r]
    exact (integrable_inner_mul_inner hmem _ _).const_mul _
  have hint2 : Integrable (fun x ↦ 2 * τ ^ 2 * (⟪r, A.toEuclideanLin x⟫_ℝ *
      ⟪A.toEuclideanLin (v - v_hat), A.toEuclideanLin x⟫_ℝ * ‖x‖ ^ 2)) μ := by
    simp_rw [inner_toEuclideanLin_eq_transpose A r, inner_toEuclideanLin_eq_transpose A]
    exact (integrable_inner_mul_inner_mul_norm_sq μ c _ _).const_mul _
  have hint3 : Integrable (fun x ↦ τ ^ 2 * (⟪r, A.toEuclideanLin x⟫_ℝ ^ 2 * ‖x‖ ^ 2)) μ :=
    (integrable_inner_toEuclideanLin_sq_mul_norm_sq μ c A r).const_mul _
  have hint01 : Integrable (fun x ↦ ‖sgdasStep A b τ v x - v_hat‖ ^ 2 +
      2 * τ * (⟪r, A.toEuclideanLin x⟫_ℝ * ⟪v - v_hat, x⟫_ℝ)) μ := hint0.add hint1
  have hint012 : Integrable (fun x ↦ ‖sgdasStep A b τ v x - v_hat‖ ^ 2 +
      2 * τ * (⟪r, A.toEuclideanLin x⟫_ℝ * ⟪v - v_hat, x⟫_ℝ) -
      2 * τ ^ 2 * (⟪r, A.toEuclideanLin x⟫_ℝ *
        ⟪A.toEuclideanLin (v - v_hat), A.toEuclideanLin x⟫_ℝ * ‖x‖ ^ 2)) μ := hint01.sub hint2
  simp_rw [sgdas_step_sub_add_norm_sq_eq A b r τ v v_hat _ hb]
  rw [integral_add hint012 hint3, integral_sub hint01 hint2, integral_add hint0 hint1,
    integral_sq_sub_sgdasStep_eq_inner μ c hb τ v]
  have hi1 : ∫ x, 2 * τ * (⟪r, A.toEuclideanLin x⟫_ℝ * ⟪v - v_hat, x⟫_ℝ) ∂μ =
      2 * τ * ⟪v - v_hat, Aᵀ.toEuclideanLin r⟫_ℝ := by
    rw [integral_const_mul]; simp_rw [inner_toEuclideanLin_eq_transpose A r]
    rw [integral_inner_mul_inner_eq hmem hiso, real_inner_comm]
  have hi2 : ∫ x, 2 * τ ^ 2 * (⟪r, A.toEuclideanLin x⟫_ℝ *
      ⟪A.toEuclideanLin (v - v_hat), A.toEuclideanLin x⟫_ℝ * ‖x‖ ^ 2) ∂μ =
      2 * τ ^ 2 * c * ⟪v - v_hat, (Aᵀ * A).toEuclideanLin (Aᵀ.toEuclideanLin r)⟫_ℝ := by
    rw [integral_const_mul]; simp_rw [inner_toEuclideanLin_eq_transpose A r,
      inner_toEuclideanLin_eq_transpose A, ← transpose_mul_self_toEuclideanLin]
    rw [integral_inner_mul_inner_mul_norm_sq μ c, real_inner_comm,
      isSymmetric_toEuclideanLin_iff.mpr (isHermitian_transpose_mul_self_real A)]
    ring
  have hi3 : ∫ x, τ ^ 2 * (⟪r, A.toEuclideanLin x⟫_ℝ ^ 2 * ‖x‖ ^ 2) ∂μ =
      τ ^ 2 * c * ‖Aᵀ.toEuclideanLin r‖ ^ 2 := by
    rw [integral_const_mul, integral_inner_toEuclideanLin_sq_mul_norm_sq μ c]; ring
  have hM : (1 - (τ * c) • (Aᵀ * A)).toEuclideanLin (Aᵀ.toEuclideanLin r) =
      Aᵀ.toEuclideanLin r - (τ * c) • (Aᵀ * A).toEuclideanLin (Aᵀ.toEuclideanLin r) := by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
    simp [Matrix.toEuclideanLin]
  rw [hi1, hi2, hi3, hM, inner_sub_right, real_inner_smul_right]; ring

/-- One-step semi-convergence inequality for inconsistent right-hand side `b + r` with `A v_hat =
b`, `r = r' + r''`, and `r'' ∈ (rg A)ᗮ`. -/
theorem integral_sq_sub_sgdasStep_add_le {m d : ℕ} [NeZero d]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {c : ℝ} [IsIsotropicSampling μ c]
    {A : Matrix (Fin m) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {v_hat : EuclideanSpace ℝ (Fin d)} (hb : A.toEuclideanLin v_hat = b)
    {r r' r'' : EuclideanSpace ℝ (Fin m)} (hr : r = r' + r'')
    (hr'' : r'' ∈ (LinearMap.range A.toEuclideanLin)ᗮ) {τ : ℝ}
    (hlam : (isHermitian_sgdasStepMatrix A τ c).spectralRadius < 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    let lam := (isHermitian_sgdasStepMatrix A τ c).spectralRadius
    ∫ x, ‖sgdasStep A (b + r) τ v x - v_hat‖ ^ 2 ∂μ ≤
      ((1 + lam) / 2) * ‖v - v_hat‖ ^ 2 +
        τ ^ 2 * (c + 2 / (1 - lam) * ‖1 - (τ * c) • (Aᵀ * A)‖ ^ 2) *
          ‖Aᵀ.toEuclideanLin r'‖ ^ 2 := by
  dsimp only
  set lam := (isHermitian_sgdasStepMatrix A τ c).spectralRadius
  have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam
  have hATr : Aᵀ.toEuclideanLin r = Aᵀ.toEuclideanLin r' := by
    have hr''_ker : r'' ∈ LinearMap.ker Aᵀ.toEuclideanLin := by
      rwa [← orthogonal_range_toEuclideanLin A]
    rw [hr, map_add, LinearMap.mem_ker.mp hr''_ker, add_zero]
  rw [integral_sgdas_step_add_eq μ c hb r τ v, hATr]
  set e := v - v_hat
  set M := (1 - (τ * c) • (Aᵀ * A))
  set w := M.toEuclideanLin (Aᵀ.toEuclideanLin r')
  have hquad : ⟪e, (sgdasStepMatrix A τ c).toEuclideanLin e⟫_ℝ ≤ lam * ‖e‖ ^ 2 :=
    inner_toEuclideanLin_le_spectralRadius (isHermitian_sgdasStepMatrix A τ c) e
  have hw_norm : ‖w‖ ≤ ‖M‖ * ‖Aᵀ.toEuclideanLin r'‖ := norm_toEuclideanLin_le_l2_opNorm M _
  have hcross_abs : 2 * τ * ⟪e, w⟫_ℝ ≤ 2 * ‖e‖ * (|τ| * ‖M‖ * ‖Aᵀ.toEuclideanLin r'‖) := by
    have h1 : 2 * τ * ⟪e, w⟫_ℝ ≤ 2 * |τ| * |⟪e, w⟫_ℝ| := by
      have : τ * ⟪e, w⟫_ℝ ≤ |τ * ⟪e, w⟫_ℝ| := le_abs_self _; rw [abs_mul] at this; linarith
    have h2 : 2 * |τ| * |⟪e, w⟫_ℝ| ≤ 2 * |τ| * (‖e‖ * ‖w‖) := by
      gcongr; exact abs_real_inner_le_norm e w
    have h3 : 2 * |τ| * (‖e‖ * ‖w‖) ≤ 2 * ‖e‖ * (|τ| * ‖M‖ * ‖Aᵀ.toEuclideanLin r'‖) := by
      have := mul_le_mul_of_nonneg_left hw_norm (norm_nonneg e); nlinarith [abs_nonneg τ]
    exact h1.trans (h2.trans h3)
  set y := |τ| * ‖M‖ * ‖Aᵀ.toEuclideanLin r'‖
  have hyoung : 2 * ‖e‖ * y ≤ ((1 - lam) / 2) * ‖e‖ ^ 2 + (2 / (1 - lam)) * y ^ 2 := by
    have hmul : 2 * (1 - lam) * (2 * ‖e‖ * y) ≤ (1 - lam) ^ 2 * ‖e‖ ^ 2 + 4 * y ^ 2 := by
      linarith [sq_nonneg ((1 - lam) * ‖e‖ - 2 * y)]
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2 * (1 - lam))
    rw [show 2 * (1 - lam) * (2 * ‖e‖ * y) / (2 * (1 - lam)) = 2 * ‖e‖ * y by
        field_simp [h1lam_pos.ne'],
      show ((1 - lam) ^ 2 * ‖e‖ ^ 2 + 4 * y ^ 2) / (2 * (1 - lam)) =
        ((1 - lam) / 2) * ‖e‖ ^ 2 + (2 / (1 - lam)) * y ^ 2 by
        field_simp [h1lam_pos.ne']; ring] at hdiv
    exact hdiv
  rw [show y ^ 2 = τ ^ 2 * ‖M‖ ^ 2 * ‖Aᵀ.toEuclideanLin r'‖ ^ 2 by
    simp only [y, mul_pow, sq_abs]] at hyoung
  linarith

/-- Full-trajectory semi-convergence bound for inconsistent right-hand side `b + r` with `A v_hat =
b`, `r = r' + r''`, `r'' ∈ (rg A)ᗮ`, and `λ = ρ(sgdasStepMatrix A τ c) < 1`. -/
theorem integral_sq_sub_sgdasIter_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m d : ℕ} [NeZero d] {μ : Measure (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    [IsIsotropicSampling μ c] {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) {A : Matrix (Fin m) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {v_hat : EuclideanSpace ℝ (Fin d)} (hb : A.toEuclideanLin v_hat = b)
    {r r' r'' : EuclideanSpace ℝ (Fin m)} (hr : r = r' + r'')
    (hr'' : r'' ∈ (LinearMap.range A.toEuclideanLin)ᗮ) {τ : ℝ}
    (hlam : (isHermitian_sgdasStepMatrix A τ c).spectralRadius < 1)
    (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    let lam := (isHermitian_sgdasStepMatrix A τ c).spectralRadius
    ∫ ω, ‖sgdasIter A (b + r) (fun _ ↦ τ) v₀ X (k + 1) ω - v_hat‖ ^ 2 ∂P ≤
      ((1 + lam) / 2) ^ (k + 1) * ‖v₀ - v_hat‖ ^ 2 +
        τ ^ 2 * (2 * ((1 - lam) * c + 2 * ‖1 - (τ * c) • (Aᵀ * A)‖ ^ 2) / (1 - lam) ^ 2) *
          ‖Aᵀ.toEuclideanLin r'‖ ^ 2 := by
  dsimp only
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set lam := (isHermitian_sgdasStepMatrix A τ c).spectralRadius
  have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam
  set ρ := (1 + lam) / 2
  set C := τ ^ 2 * (c + 2 / (1 - lam) * ‖1 - (τ * c) • (Aᵀ * A)‖ ^ 2) *
    ‖Aᵀ.toEuclideanLin r'‖ ^ 2
  have hlam0 : 0 ≤ lam := Matrix.IsHermitian.spectralRadius_nonneg _
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hC0 : 0 ≤ C := by
    have hc_nn : 0 ≤ c := zero_le_one.trans (one_le_constant μ c)
    dsimp [C]; positivity
  have hstep : ∀ j,
      ∫ ω, ‖sgdasIter A (b + r) (fun _ ↦ τ) v₀ X (j + 1) ω - v_hat‖ ^ 2 ∂P ≤
        ρ * ∫ ω, ‖sgdasIter A (b + r) (fun _ ↦ τ) v₀ X j ω - v_hat‖ ^ 2 ∂P + C := fun j ↦ by
    have h1 := integrable_sq_sub_sgdasIter μ c hind hX A (b + r) (fun _ ↦ τ) v₀ v_hat j
    have hcont : Continuous
        (Function.uncurry fun v x ↦ ‖sgdasStep A (b + r) τ v x - v_hat‖ ^ 2) :=
      ((continuous_sgdasStep A (b + r) τ).sub continuous_const).norm.pow 2
    have hmono := integral_sgdasIter_succ_mono μ c hind hX A (b + r) (fun _ ↦ τ) v₀ j hcont
      (fun v x ↦ ⟨sq_nonneg _, sq_norm_sub_sgdasStep_le A (b + r) τ v_hat v x⟩)
      ((h1.const_mul ρ).add (integrable_const C))
      (fun v ↦ integral_sq_sub_sgdasStep_add_le μ hb hr hr'' hlam v)
    simp_rw [sgdasIter_succ]
    rw [integral_add (h1.const_mul ρ) (integrable_const C), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hmono
    exact hmono
  have haff := affine_contraction_le
    (a := fun j ↦ ∫ ω, ‖sgdasIter A (b + r) (fun _ ↦ τ) v₀ X j ω - v_hat‖ ^ 2 ∂P)
    hρ0 hρ1 hC0 hstep (k + 1)
  have h1p : 1 - ρ = (1 - lam) / 2 := by simp only [ρ]; ring
  rw [h1p] at haff
  rw [show C / ((1 - lam) / 2) =
      τ ^ 2 * (2 * ((1 - lam) * c + 2 * ‖1 - (τ * c) • (Aᵀ * A)‖ ^ 2) / (1 - lam) ^ 2) *
        ‖Aᵀ.toEuclideanLin r'‖ ^ 2 by
    simp only [C]; field_simp [h1lam_pos.ne']] at haff
  simpa [sgdasIter_zero] using haff

/-- Canonical orthogonal-projection form with `r' = (LinearMap.range
A.toEuclideanLin).starProjection r`. -/
theorem integral_sq_sub_sgdasIter_add_starProjection_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} [NeZero d] {μ : Measure (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    [IsIsotropicSampling μ c] {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) {A : Matrix (Fin m) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {v_hat : EuclideanSpace ℝ (Fin d)} (hb : A.toEuclideanLin v_hat = b)
    (r : EuclideanSpace ℝ (Fin m)) {τ : ℝ}
    (hlam : (isHermitian_sgdasStepMatrix A τ c).spectralRadius < 1)
    (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    let lam := (isHermitian_sgdasStepMatrix A τ c).spectralRadius
    let r' := (LinearMap.range A.toEuclideanLin).starProjection r
    ∫ ω, ‖sgdasIter A (b + r) (fun _ ↦ τ) v₀ X (k + 1) ω - v_hat‖ ^ 2 ∂P ≤
      ((1 + lam) / 2) ^ (k + 1) * ‖v₀ - v_hat‖ ^ 2 +
        τ ^ 2 * (2 * ((1 - lam) * c + 2 * ‖1 - (τ * c) • (Aᵀ * A)‖ ^ 2) / (1 - lam) ^ 2) *
          ‖Aᵀ.toEuclideanLin r'‖ ^ 2 := by
  dsimp only
  let r' := (LinearMap.range A.toEuclideanLin).starProjection r
  let r'' := (LinearMap.range A.toEuclideanLin)ᗮ.starProjection r
  have hr : r = r' + r'' := (Submodule.starProjection_add_starProjection_orthogonal r).symm
  have hr'' : r'' ∈ (LinearMap.range A.toEuclideanLin)ᗮ := Submodule.starProjection_apply_mem _ r
  exact integral_sq_sub_sgdasIter_add_le hind hX hb hr hr'' hlam v₀ k

end InconsistentSystems

end Papers.arxiv_2306_01946

end

end
